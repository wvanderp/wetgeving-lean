"""Tooling voor de regelingen onder `wetgeving/`.

Elke regeling is een eigen Lean-bibliotheekdeel:

    wetgeving/<Map>/README.md           verwijzingen, bron en taken (handmatig)
    wetgeving/<Map>/H01/ … H10/*.lean   formalisering per hoofdstuk (handmatig)
    wetgeving/<Map>.lean                rootmodule met regelingsgegevens (gegenereerd)
    wetgeving.lean                      importeert alle regelingen (gegenereerd)

Gebruik:

    python -I tools/wetgeving.py sync [--check]
        Schrijf de rootmodules en `wetgeving.lean` opnieuw. Met --check: alleen
        controleren of ze actueel zijn (exitcode 1 als dat niet zo is).

    python -I tools/wetgeving.py nieuw <Map> <hoofdstuk> <Onderwerp> [--naam NAAM] [--bron URL]
        Maak `wetgeving/<Map>/H<nn>/<Onderwerp>.lean` (en zo nodig de README) en sync.
        <hoofdstuk> is een nummer (4 → H04) of een eigen mapnaam (bijv. Boek6).

    python -I tools/wetgeving.py graaf [--zonder-lean]
        Bouw de afhankelijkheidsboom vanaf de APV. Combineert
          * geplande verwijzingen uit de README's (APV-artikel → regeling, regeling → regeling),
          * formele verwijzingen uit Lean (`lake exe afhankelijkheden`): welke declaratie
            gebruikt welke constante uit een andere regeling.
        Schrijft AFHANKELIJKHEDEN.md en wetgeving/afhankelijkheden.json.
"""
import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys
from collections import defaultdict

ROOT = pathlib.Path(__file__).resolve().parent.parent
WET = ROOT / "wetgeving"
GEEN_REGELING = {"Basis"}
KOP = "-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan."
ID = re.compile(r"\b(BWBR\d{7}|CVDR\d+|CELEX[:%3A]*\w+|\d{4}/\d+/E[GU])\b")
LINK = re.compile(r"\]\(\.\./([A-Za-z0-9]+)/README\.md\)")
APV_ART = re.compile(r"(?<![\d.:])([1-6]):(\d+[a-z]?)(?![\d:])")
LEAN_ART = re.compile(
    r"^\s*(?:theorem|def|structure|inductive|abbrev)\s+[Aa]rt(\d+[a-z]{0,2})(?:_(\d+[a-z]{0,2}))?(?=_|\s)", re.M)


# --------------------------------------------------------------------------- regelingen

def regelingen():
    return sorted(d.name for d in WET.iterdir()
                  if d.is_dir() and d.name not in GEEN_REGELING and (d / "README.md").exists())


def readme(map_):
    return (WET / map_ / "README.md").read_text(encoding="utf-8")


def gegevens(map_):
    tekst = readme(map_)
    titel = next((r[2:].strip() for r in tekst.splitlines() if r.startswith("# ")), map_)
    url = re.search(r"\((https?://[^)\s]+)\)", tekst)
    ident = ID.search(url[1]) if url else None
    return {"map": map_, "naam": titel, "bron": url[1] if url else None,
            "id": ident[1] if ident else None}


def modules(map_):
    """Hoofdstukmodules van een regeling, als Lean-modulenamen."""
    base = WET / map_
    return sorted(
        "wetgeving." + ".".join(p.relative_to(WET).with_suffix("").parts)
        for p in base.rglob("*.lean"))


def lean_artikelen(map_):
    gevonden = set()
    for p in (WET / map_).rglob("*.lean"):
        for m in LEAN_ART.finditer(p.read_text(encoding="utf-8")):
            gevonden.add(f"{m[1]}:{m[2]}" if m[2] else m[1])
    return gevonden


def lean_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_opt(s):
    return f"some {lean_str(s)}" if s else "none"


def root_module(map_):
    g = gegevens(map_)
    imports = ["wetgeving.Basis.Regeling"] + modules(map_)
    regels = [KOP] + [f"import {m}" for m in imports] + [
        "",
        "/-!",
        f"# {g['naam']}",
        "",
        f"Verwijzingen en taken: `wetgeving/{map_}/README.md`. Formalisering per hoofdstuk in",
        f"`wetgeving/{map_}/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).",
        "-/",
        "",
        f"namespace Wetgeving.{map_}",
        "",
        "def regeling : Regelingsgegevens where",
        f"  map := {lean_str(map_)}",
        f"  naam := {lean_str(g['naam'])}",
        f"  id := {lean_opt(g['id'])}",
        f"  bron := {lean_opt(g['bron'])}",
        "",
        f"end Wetgeving.{map_}",
        "",
    ]
    return "\n".join(regels)


def bibliotheek():
    regels = [KOP, "import wetgeving.Basis.Regeling", "import wetgeving.Basis.Tijd",
              "import wetgeving.Basis.Kalender"]
    regels += [f"import wetgeving.{m}" for m in regelingen()]
    return "\n".join(regels) + "\n"


def gewenst():
    bestanden = {WET / f"{m}.lean": root_module(m) for m in regelingen()}
    bestanden[ROOT / "wetgeving.lean"] = bibliotheek()
    return bestanden


def sync(check=False):
    verouderd = []
    for pad, inhoud in gewenst().items():
        huidig = pad.read_text(encoding="utf-8") if pad.exists() else None
        if huidig != inhoud:
            verouderd.append(pad.relative_to(ROOT).as_posix())
            if not check:
                pad.write_bytes(inhoud.encode("utf-8"))
    bekend = {f"{m}.lean" for m in regelingen()}
    los = [p.name for p in WET.glob("*.lean") if p.name not in bekend]
    if los:
        print("Rootmodule zonder regelingsmap: " + ", ".join(los), file=sys.stderr)
    if check:
        for p in verouderd:
            print(f"verouderd: {p}")
        return 1 if verouderd or los else 0
    print(f"{len(regelingen())} regelingen, {len(verouderd)} bestanden bijgewerkt")
    return 0


# --------------------------------------------------------------------------- nieuw

def nieuw(map_, hoofdstuk, onderwerp, naam=None, bron=None):
    for deel, wat in ((map_, "Map"), (onderwerp, "Onderwerp")):
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", deel):
            sys.exit(f"{wat} moet een Lean-identificatie in PascalCase zijn: {deel}")
    hmap = f"H{int(hoofdstuk):02d}" if hoofdstuk.isdigit() else hoofdstuk
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", hmap):
        sys.exit(f"Ongeldige hoofdstukmap: {hmap}")
    base = WET / map_
    if not (base / "README.md").exists():
        base.mkdir(parents=True, exist_ok=True)
        regels = [f"# {naam or map_}", ""]
        if bron:
            regels += [f"[Brondocument]({bron})", ""]
        (base / "README.md").write_text("\n".join(regels), encoding="utf-8", newline="\n")
    doel = base / hmap / f"{onderwerp}.lean"
    if doel.exists():
        sys.exit(f"Bestaat al: {doel.relative_to(ROOT).as_posix()}")
    doel.parent.mkdir(parents=True, exist_ok=True)
    titel = gegevens(map_)["naam"]
    doel.write_text("\n".join([
        "import wetgeving.Basis.Tijd",
        "",
        "/-!",
        f"# {titel}, {hmap}: {onderwerp}",
        "",
        "Bron en peildatum: zie de README van deze regeling. Noem declaraties bij een artikel",
        "`art<h>_<n>_…` (hoofdstuknummering, 4:20b) of `art<n>_…` (doorlopend, 151b); dan",
        "herkent `tools/wetgeving.py graaf` het artikel.",
        "-/",
        "",
        f"namespace Wetgeving.{map_}",
        "",
        f"end Wetgeving.{map_}",
        "",
    ]), encoding="utf-8", newline="\n")
    print(f"aangemaakt: {doel.relative_to(ROOT).as_posix()}")
    return sync()


# --------------------------------------------------------------------------- graaf

def geldige_apv_artikelen():
    artikelen = json.loads((ROOT / "bron" / "artikelen.json").read_text(encoding="utf-8"))
    return {a["id"] for a in artikelen}


def geplande_verwijzingen(map_, apv):
    """(APV-artikelen die naar deze regeling verwijzen, APV-hoofdstukken, gelinkte regelingen)."""
    tekst = readme(map_)
    artikelen, hoofdstukken = set(), set()
    # De inleiding (vóór de eerste ##-kop) noemt verwijzingen uit hoofdstuk 1 en uit de
    # toelichting. "APV 1:2 via art. 145 Gemeentewet" is indirect: die loopt via de link.
    sectie = "inleiding"
    for regel in tekst.splitlines():
        if regel.startswith("# "):
            continue
        kop = re.match(r"## Hoofdstuk (\d)", regel)
        if kop:
            sectie = kop[1]
            continue
        if regel.startswith("## "):
            sectie = None
        if sectie is None or not regel.strip() or regel.startswith("["):
            continue
        if sectie == "inleiding":
            if "APV" not in regel or " via " in regel or regel.lstrip().startswith("- "):
                continue
            stukken = [regel]
        else:
            if not regel.lstrip().startswith("- "):
                continue
            hoofdstukken.add(sectie)
            stukken = regel.split(";")
        gevonden = set()
        for stuk in stukken:
            delen = stuk.split("→")
            links = [delen[0]] + [re.split(r"\.\s", d)[-1] for d in delen[1:-1] if re.search(r"\.\s", d)]
            for l in links:
                for m in APV_ART.finditer(l):
                    if f"{m[1]}:{m[2]}" in apv:
                        gevonden.add(f"{m[1]}:{m[2]}" if m[2] else m[1])
        artikelen |= gevonden
        if sectie == "inleiding":
            hoofdstukken |= {a.split(":")[0] for a in gevonden} or {"toelichting"}
    gelinkt = {m[1] for m in LINK.finditer(tekst)} - {map_}
    return artikelen, hoofdstukken, gelinkt


STATUS = re.compile(r"^Status: (alleen toelichting|intern)\b", re.M)


def readme_status(map_):
    """`Status: alleen toelichting` (geen APV-norm hangt ervan af) of `Status: intern`
    (geen regeling, maar verwijzingen binnen de APV zelf), op een eigen regel in de README."""
    m = STATUS.search(readme(map_))
    return m[1] if m else None


def lake():
    for kandidaat in (shutil.which("lake"), pathlib.Path.home() / ".elan" / "bin" / "lake.exe",
                      pathlib.Path.home() / ".elan" / "bin" / "lake"):
        if kandidaat and pathlib.Path(kandidaat).exists():
            return str(kandidaat)
    sys.exit("lake niet gevonden; gebruik --zonder-lean")


def lean_verwijzingen():
    subprocess.run([lake(), "build"], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    uit = subprocess.run([lake(), "exe", "afhankelijkheden"], cwd=ROOT, check=True,
                         capture_output=True, text=True, encoding="utf-8").stdout
    return json.loads(uit)


def graaf(zonder_lean=False):
    apv = geldige_apv_artikelen()
    maps = regelingen()
    knopen = {}
    randen = []  # {van, naar, soort, vanArtikel, naarArtikel, ...}
    for m in maps:
        g = gegevens(m)
        artikelen, hoofdstukken, gelinkt = geplande_verwijzingen(m, apv)
        g |= {"leanModules": modules(m), "leanArtikelen": sorted(lean_artikelen(m)),
              "apvArtikelen": sorted(artikelen), "apvHoofdstukken": sorted(hoofdstukken),
              "status": readme_status(m)}
        knopen[m] = g
        if artikelen or hoofdstukken:
            randen.append({"van": "APV", "naar": m, "soort": "gepland",
                           "artikelen": sorted(artikelen)})
        for doel in sorted(gelinkt & set(maps)):
            randen.append({"van": m, "naar": doel, "soort": "gepland", "artikelen": []})
    lean = [] if zonder_lean else lean_verwijzingen()
    for r in lean:
        randen.append({"van": r["van"], "naar": r["naar"], "soort": "lean",
                       "vanArtikel": r["vanArtikel"], "naarArtikel": r["naarArtikel"],
                       "voorbeeld": r["voorbeeld"], "aantal": r["aantal"]})

    kinderen = defaultdict(set)
    for r in randen:
        kinderen[r["van"]].add(r["naar"])
    apv_gewicht = {m: len(knopen[m]["apvArtikelen"]) for m in maps}
    lean_in = defaultdict(set)
    for r in lean:
        lean_in[r["naar"]].add((r["van"], r["vanArtikel"], r["naarArtikel"]))

    def status(m):
        k = knopen[m]
        if k["leanModules"]:
            return f"🟩 {len(k['leanArtikelen'])} art. in Lean"
        return {"alleen toelichting": "⚪ alleen toelichting", "intern": "⚪ intern"}.get(k["status"], "⬜")

    def label(m):
        k = knopen[m]
        delen = [f"[{k['naam']}](wetgeving/{m}/README.md)", status(m)]
        if k["apvArtikelen"]:
            delen.append(f"APV {len(k['apvArtikelen'])} art.")
        if lean_in[m]:
            delen.append(f"{len(lean_in[m])} formele verwijzingen")
        return " · ".join(delen)

    # Boom: breedte-eerst, zodat elke regeling op haar kortste afstand tot de APV staat.
    diepte = {"APV": 0}
    rij = ["APV"]
    for knoop in rij:
        for kind in kinderen[knoop]:
            if kind not in diepte and kind in knopen:
                diepte[kind] = diepte[knoop] + 1
                rij.append(kind)

    def volgorde(m):
        return (-len(lean_in[m]), -apv_gewicht.get(m, 0), m)

    regels = ["# Afhankelijkheden", "",
              "_Gegenereerd door `tools/wetgeving.py graaf`._", "",
              "De APV is de wortel. Een regeling staat onder de regeling via welke zij het eerst",
              "bereikt wordt; ↩ betekent dat zij al hoger in de boom staat.",
              "",
              "* 🟩 in Lean, voor zover de APV de regeling nodig heeft · ⬜ nog niet in Lean",
              "* ⚪ geen formalisering nodig: alleen de toelichting van de APV noemt de regeling, of het",
              "  is een interne verwijzing van de APV",
              "* *APV n art.*: zoveel APV-artikelen verwijzen volgens de README naar de regeling",
              "* *formele verwijzingen*: (artikel → artikel)-paren waarbij Lean-code de regeling echt gebruikt",
              ""]
    bereikt = [m for m in maps if m in diepte]
    geformaliseerd = [m for m in maps if knopen[m]["leanModules"]]
    # Formeel bereikbaar: langs Lean-verwijzingen vanaf de APV, dus via code die de regeling gebruikt.
    lean_uit = defaultdict(set)
    for r in lean:
        lean_uit[r["van"]].add(r["naar"])
    formeel, wachtrij = set(), ["APV"]
    while wachtrij:
        for kind in lean_uit[wachtrij.pop()] - formeel:
            formeel.add(kind)
            wachtrij.append(kind)
    los = [m for m in geformaliseerd if m not in formeel]
    open_ = [m for m in maps if not knopen[m]["leanModules"] and not knopen[m]["status"]]
    regels += [f"**{len(geformaliseerd)}** van de {len(maps)} regelingen hebben Lean-code, "
               f"**{len(geformaliseerd) - len(los)}** daarvan zijn vanaf de APV formeel bereikbaar. "
               f"{len(maps) - len(geformaliseerd) - len(open_)} hoeven niet in Lean (⚪); "
               f"**{len(open_)}** staan nog open (⬜).", ""]
    if not zonder_lean:
        regels += ["## Niet gekoppeld", "",
                   "Regelingen met Lean-code die geen enkele keten van Lean-verwijzingen vanaf de APV bereikt.", ""]
        regels += [f"- [{knopen[m]['naam']}](wetgeving/{m}/README.md)" for m in los] or ["Geen."]
        regels += [""]
    regels += ["## Boom", ""]

    def boom(knoop, niveau, pad):
        for kind in sorted(kinderen[knoop], key=volgorde):
            if kind not in knopen:
                continue
            prefix = "  " * (niveau + 1) + "- "
            if diepte.get(kind) != niveau + 1 or kind in pad:
                regels.append(prefix + f"↩ {knopen[kind]['naam']}")
                continue
            regels.append(prefix + label(kind))
            boom(kind, niveau + 1, pad | {kind})

    regels.append("- **APV Nissewaard** (`ApvNissewaard/`)")
    regels_voor = len(regels)
    boom("APV", 0, frozenset())
    if len(regels) == regels_voor:
        regels.append("  - (geen verwijzingen gevonden)")

    regels += ["", "## Volgende kandidaten", "",
               "Regelingen zonder Lean-code, gesorteerd op het aantal APV-artikelen dat ernaar verwijst.", "",
               "| Regeling | APV-artikelen | Hoofdstukken |", "|---|---|---|"]
    kandidaten = sorted((m for m in open_ if m in diepte),
                        key=lambda m: (-apv_gewicht[m], m))
    for m in kandidaten[:25]:
        k = knopen[m]
        regels.append(f"| [{k['naam']}](wetgeving/{m}/README.md) | {len(k['apvArtikelen'])} | "
                      f"{', '.join(k['apvHoofdstukken'])} |")

    regels += ["", "## Formele verwijzingen (Lean)", ""]
    if zonder_lean:
        regels.append("_Overgeslagen (--zonder-lean)._")
    elif not lean:
        regels.append("_Geen._")
    else:
        regels += ["| Van | Artikel | Naar | Artikel | Voorbeeld |", "|---|---|---|---|---|"]
        for r in sorted(lean, key=lambda r: (r["van"], r["vanArtikel"] or "", r["naar"], r["naarArtikel"] or "")):
            regels.append(f"| {r['van']} | {r['vanArtikel'] or '–'} | {r['naar']} | "
                          f"{r['naarArtikel'] or '–'} | `{r['voorbeeld']}` |")

    onbereikt = [m for m in maps if m not in diepte]
    regels += ["", "## Niet bereikbaar vanaf de APV", ""]
    regels += [f"- [{knopen[m]['naam']}](wetgeving/{m}/README.md)" for m in onbereikt] or ["_Geen._"]

    (ROOT / "AFHANKELIJKHEDEN.md").write_text("\n".join(regels) + "\n", encoding="utf-8", newline="\n")
    (WET / "afhankelijkheden.json").write_text(
        json.dumps({"regelingen": knopen, "verwijzingen": randen}, ensure_ascii=False, indent=1) + "\n",
        encoding="utf-8", newline="\n")
    print(f"{len(bereikt)}/{len(maps)} regelingen bereikbaar vanaf de APV, "
          f"{len(geformaliseerd)} met Lean-code, {len(lean)} formele verwijzingen")
    return 0


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("sync")
    s.add_argument("--check", action="store_true")
    n = sub.add_parser("nieuw")
    n.add_argument("map")
    n.add_argument("hoofdstuk")
    n.add_argument("onderwerp")
    n.add_argument("--naam")
    n.add_argument("--bron")
    g = sub.add_parser("graaf")
    g.add_argument("--zonder-lean", action="store_true")
    a = p.parse_args()
    if a.cmd == "sync":
        return sync(a.check)
    if a.cmd == "nieuw":
        return nieuw(a.map, a.hoofdstuk, a.onderwerp, a.naam, a.bron)
    return graaf(a.zonder_lean)


if __name__ == "__main__":
    sys.exit(main())
