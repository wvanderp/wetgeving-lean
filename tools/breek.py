"""Breekproef: verander telkens één ding in een definitie en kijk of een bewijs dat merkt.

Gebruik:
  python3 -I tools/breek.py <bestand of map> ...                 twintig getrokken veranderingen
  python3 -I tools/breek.py <bestand of map> ... --aantal 100    meer; `--alles` probeert ze allemaal
  python3 -I tools/breek.py <bestand of map> ... --alleen <id>   dezelfde verandering opnieuw, na een nieuwe stelling

Het script werkt met kopieën buiten de repo en verandert hier niets. Draai eerst `lake build`.
Het kijkt eerst in het bestand zelf en daarna in de bestanden die ervan afhangen en de regel noemen, ook via een andere definitie.
Een verandering waarmee de definitie zelf niet meer klopt voor Lean, telt niet mee: dan heeft geen bewijs iets gevangen.
Een id is `<bestand>/<definitie>#<nummer>` en blijft gelijk zolang de definitie niet verandert.
"""
import argparse
import collections
import concurrent.futures
import contextlib
import json
import os
import pathlib
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import lees  # noqa: E402

WORTEL = lees.WORTEL
BOUW = WORTEL / ".lake/build/lib/lean"
HOOFDMAPPEN = ("Basis", "Bronnen", "Wetgeving", "Rechtspraak", "Bekendmakingen")
WISSEL = {"&&": "||", "||": "&&", "∧": "∨", "∨": "∧", "≤": "<", "<": "≤", "≥": ">", ">": "≥", "!=": "==", "==": "!=", "!": "",
          "true": "false", "false": "true", "min": "max", "max": "min", ".all": ".any", ".any": ".all"}
TEKEN = re.compile(r"&&|\|\||∧|∨|≤|≥|!=|==|(?<= )[<>](?= )|(?<![\w.])!(?=[\w(])|\b(?:true|false|min|max)\b|\.(?:all|any)\b"
                   r"|(?<![\w.×])\d+(?![\w.])")


def maskeer(s):
    """Vervang toelichting en tekst tussen aanhalingstekens door spaties, zodat elke plaats gelijk blijft."""
    return re.sub(r"/-.*?-/|--[^\n]*|\"(?:\\.|[^\"\\])*\"", lambda m: re.sub(r"[^\n]", " ", m[0]), s, flags=re.S)


class Bestand:
    def __init__(self, pad):
        self.pad = pad
        self.tekst = pad.read_text(encoding="utf-8")
        self.module = ".".join(pad.relative_to(WORTEL).with_suffix("").parts)
        self._blokken = None

    @property
    def blokken(self):
        """(soort, naam, eerste regel, laatste regel, begin, gemaskeerde tekst) van elke declaratie."""
        if self._blokken is None:
            begin_van = [0]
            for regel in self.tekst.split("\n"):
                begin_van.append(begin_van[-1] + len(regel) + 1)
            self._blokken = []
            for nr, blok in lees.blokken(self.tekst):
                code = maskeer(blok)
                kop = re.search(lees.KOP.pattern.replace("^(?:@", r"^[ \t]*(?:@", 1), code, re.M)
                if kop:
                    self._blokken.append((kop[1], kop[2], nr, nr + blok.count("\n"), begin_van[nr - 1], code))
        return self._blokken

    def veranderingen(self):
        for soort, naam, eerste, laatste, begin, code in self.blokken:
            if soort not in ("def", "abbrev") or naam.startswith("voorbeeld"):
                continue
            # De kop en haar standaardwaarden blijven zoals zij zijn; `handtekening` telt de haakjes.
            kop = re.search(r"\b(?:def|abbrev)\b", code).start()
            lichaam = kop + len(lees.handtekening(code[kop:]))
            for n, m in enumerate(TEKEN.finditer(code, lichaam), 1):
                nieuw = str(int(m[0]) + 1) if m[0].isdigit() else WISSEL[m[0]]
                yield {"id": f"{self.pad.stem}/{naam}#{n}", "bestand": self, "naam": naam, "regels": (eerste, laatste),
                       "van": begin + m.start(), "tot": begin + m.end(), "nieuw": nieuw}


def lean(bestand, zoekpad, uitvoer=None, hoofdmap=WORTEL):
    """Geeft de regel van de eerste fout, 0 als alles klopt, of None als het te lang duurt."""
    opdracht = [LEAN, "-DmaxErrors=1", *(["-o", str(uitvoer)] if uitvoer else []), str(bestand)]
    # Te weinig geheugen is geen fout in het bewijs: Lean meldt "failed to allocate" op regel 1 of stopt met bad_alloc.
    for wacht in (15, 60, 0):
        try:
            r = subprocess.run(opdracht, cwd=hoofdmap, env={**os.environ, "LEAN_PATH": str(zoekpad)}, capture_output=True,
                               encoding="utf-8", errors="replace", timeout=180)
        except subprocess.TimeoutExpired:
            return None
        if not re.search(r"failed to allocate|bad_alloc|out of memory", r.stdout + r.stderr):
            break
        if not wacht:
            raise RuntimeError(f"Te weinig geheugen voor {bestand}: {(r.stdout + r.stderr)[-400:]}")
        time.sleep(wacht)
    if r.returncode == 0:
        return 0
    fout = re.search(r":(\d+):\d+: error", r.stdout + r.stderr)
    if not fout:
        raise RuntimeError(f"Lean stopte zonder foutmelding over {bestand}: {(r.stdout + r.stderr)[-400:]}")
    return int(fout[1])


def koppel(naar, van):
    """Een link van `naar` naar `van`. Windows staat symbolische links niet zomaar toe, wel junctions en harde links."""
    if os.name != "nt":
        naar.symlink_to(van)
    elif van.is_dir():
        import _winapi
        _winapi.CreateJunction(str(van), str(naar))
    else:
        os.link(van, naar)


def schaduw(map_, module, olean):
    """Een zoekpad waarin alleen `module` anders is; de rest zijn links naar de echte bouw."""
    hier, echt = map_, BOUW
    delen = module.split(".")
    for deel in delen:
        hier.mkdir(exist_ok=True)
        for p in echt.iterdir():
            # Op Windows kan de map op schijf `wetgeving` heten; zonder normcase kwam er een link naar de hele echte map.
            naam = os.path.normcase(p.name)
            if naam not in map(os.path.normcase, (deel, delen[-1] + ".olean")) or (naam == os.path.normcase(deel) and deel == delen[-1]):
                koppel(hier / p.name, p)
        hier, echt = hier / deel, echt / deel
    olean.rename(hier.parent / f"{delen[-1]}.olean")


class Verwijzingen:
    """Welke declaratie welke noemt, zoals Lean dat bij de bouw in de .ilean-bestanden bewaart."""

    def __init__(self, alle):
        self.bestand = {b.module: b for b in alle}
        self.gebruikers, self.regels = collections.defaultdict(set), {}
        for b in alle:
            pad = (BOUW / pathlib.Path(*b.module.split("."))).with_suffix(".ilean")
            if not pad.exists():
                continue
            inhoud = json.loads(pad.read_text(encoding="utf-8"))
            for naam, plaats in inhoud["decls"].items():
                self.regels[b.module, naam] = plaats[4]
            # Afwisselend een sleutel [soort, module, naam] en de plaatsen; het vijfde veld is de declaratie waarin het staat.
            verwijzingen = inhoud["references"]
            for sleutel, plaatsen in zip(verwijzingen[::2], verwijzingen[1::2]):
                if len(sleutel) == 3:
                    self.gebruikers[sleutel[2]] |= {(b.module, u[4]) for u in plaatsen["usages"] if len(u) > 4}

    def is_bewijs(self, module, naam):
        """Een stelling of voorbeeld; alles wat geen gewone declaratie is, telt voor de zekerheid ook als bewijs."""
        regel = self.regels.get((module, naam))
        return regel is None or bool(re.search(r"\b(theorem|example)\b", self.bestand[module].tekst.split("\n")[regel]))

    def bewijzen(self, bestand, naam, eerste, laatste):
        """De andere bestanden met een bewijs dat de regel noemt, rechtstreeks of via andere definities; de dichtstbijzijnde eerst."""
        rand = {n for (m, n), regel in self.regels.items()
                if m == bestand.module and eerste <= regel + 1 <= laatste and (n == naam or n.endswith("." + naam))}
        if not rand:
            raise RuntimeError(f"{naam} staat niet in de bouw van {bestand.module}; draai eerst `lake build`")
        gezien, raak = set(rand), []
        while rand:
            nieuw = set()
            for module, wie in sorted(set().union(*(self.gebruikers[n] for n in rand))):
                if self.is_bewijs(module, wie):
                    if module != bestand.module and self.bestand[module] not in raak:
                        raak.append(self.bestand[module])
                elif wie not in gezien:
                    nieuw.add(wie)
            gezien |= nieuw
            rand = nieuw
        return raak


OVER = []  # tijdelijke mappen die nog niet weg konden


@contextlib.contextmanager
def tijdelijk():
    """Een tijdelijke map. Windows verwijdert geen link naar een bestand dat een andere Lean nog leest; `ruim_op` probeert het dan later."""
    d = tempfile.mkdtemp(prefix="breekproef-")
    try:
        yield pathlib.Path(d)
    finally:
        try:
            shutil.rmtree(d)
        except PermissionError:
            OVER.append(d)


def ruim_op():
    for d in OVER:
        try:
            shutil.rmtree(d)
        except PermissionError:
            print(f"Niet opgeruimd: {d}")


def proef(v, verwijzingen, hooguit):
    b = v["bestand"]
    tekst = b.tekst[:v["van"]] + v["nieuw"] + b.tekst[v["tot"]:]
    with tijdelijk() as d:
        # Hetzelfde modulepad als het origineel, want Lean leidt de modulenaam daarvan af.
        kopie, olean = d / "bron" / b.pad.relative_to(WORTEL), d / "kopie.olean"
        kopie.parent.mkdir(parents=True)
        kopie.write_text(tekst, encoding="utf-8")
        regel = lean(kopie, BOUW, olean, d / "bron")
        if regel is None:
            return "te lang", b.pad.stem
        if regel:
            return ("ongeldig" if v["regels"][0] <= regel <= v["regels"][1] else "gevangen"), b.pad.stem
        verder = verwijzingen.bewijzen(b, v["naam"], *v["regels"])
        if verder:
            schaduw(d / "pad", b.module, olean)
        for a in verder[:hooguit]:
            regel = lean(a.pad, d / "pad")
            if regel is None:
                return "te lang", a.pad.stem
            if regel:
                return "gevangen", a.pad.stem
        return "gemist", f"{min(hooguit, len(verder))} van {len(verder)} andere bestanden bekeken"


def toon(v):
    s, a, z = v["bestand"].tekst, v["van"], v["tot"]
    plat = lambda t: re.sub(r"\s+", " ", t)  # noqa: E731
    return f"{plat(s[max(0, a - 60):a])}⟦{s[a:z]}→{v['nieuw'] or 'weg'}⟧{plat(s[z:z + 50])}"


def main():
    global LEAN
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))  # ruim ook bij afbreken de kopieën op
    sys.stdout.reconfigure(encoding="utf-8")
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("paden", nargs="+")
    p.add_argument("--aantal", type=int, default=20)
    p.add_argument("--alles", action="store_true")
    p.add_argument("--alleen", nargs="+", metavar="ID")
    p.add_argument("--bestanden", type=int, default=6, help="hoeveel andere bestanden hooguit per verandering, de dichtstbijzijnde eerst")
    p.add_argument("--zaad", type=int, default=random.randrange(10**6), help="om dezelfde trekking te herhalen")
    p.add_argument("--taken", type=int, default=2, help="hoeveel keer Lean tegelijk; elk vraagt tot 2 GB")
    a = p.parse_args()

    # Niet met `which`: dat bestaat niet op Windows, of geeft daar een pad dat Python niet kan openen.
    map_ = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=WORTEL, capture_output=True, text=True, check=True).stdout.strip()
    LEAN = str(pathlib.Path(map_, "bin", "lean.exe" if os.name == "nt" else "lean"))
    alle = [Bestand(f) for m in HOOFDMAPPEN for f in sorted((WORTEL / m).rglob("*.lean"))]
    gekozen = {f.resolve() for f in lees.bestanden(a.paden)}
    doel = [b for b in alle if b.pad in gekozen and "Scenarios" not in b.pad.parts]
    mogelijk = [v for b in doel for v in b.veranderingen()]
    if a.alleen:
        onbekend = set(a.alleen) - {v["id"] for v in mogelijk}
        if onbekend:
            sys.exit(f"Onbekend: {', '.join(sorted(onbekend))}")
        keus = [v for v in mogelijk if v["id"] in a.alleen]
    elif a.alles:
        keus = mogelijk
    else:
        keus = random.Random(a.zaad).sample(mogelijk, min(a.aantal, len(mogelijk)))
    if not keus:
        sys.exit("Hier valt niets te veranderen.")

    verwijzingen = Verwijzingen(alle)
    with concurrent.futures.ThreadPoolExecutor(a.taken) as pool:
        # Zonder deze nulmeting zou een verouderde bouw elke verandering 'gevangen' noemen.
        geraakt = sorted({v["bestand"].pad for v in keus})
        kapot = [str(f) for f, regel in zip(geraakt, pool.map(lambda f: lean(f, BOUW), geraakt)) if regel != 0]
        if kapot:
            sys.exit(f"Zonder verandering al fout; draai eerst `lake build`: {', '.join(kapot)}")
        trekking = "" if a.alles or a.alleen else f" (zaad {a.zaad})"
        print(f"{len(keus)} van {len(mogelijk)} mogelijke veranderingen{trekking}", flush=True)
        tel, elders = collections.Counter(), 0
        for v, (uitslag, waar) in zip(keus, pool.map(lambda v: proef(v, verwijzingen, a.bestanden), keus)):
            tel[uitslag] += 1
            elders += uitslag == "gevangen" and waar != v["bestand"].pad.stem
            if uitslag in ("gemist", "te lang"):
                regel = v["bestand"].tekst.count("\n", 0, v["van"]) + 1
                print(f"\n{uitslag}: {v['id']}  ({v['bestand'].pad.relative_to(WORTEL)}:{regel}; {waar})\n  {toon(v)}", flush=True)
    print(f"\n{tel['gevangen']} gevangen (waarvan {elders} pas in een ander bestand), {tel['gemist']} gemist, "
          f"{tel['ongeldig']} ongeldig, {tel['te lang']} te lang")
    ruim_op()
    return 1 if tel["gemist"] or tel["te lang"] else 0


if __name__ == "__main__":
    sys.exit(main())
