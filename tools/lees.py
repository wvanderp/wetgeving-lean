"""Lees zuinig: alleen de regels of de wettekst die je nodig hebt, niet het hele bestand.

Gebruik:
  python3 -I tools/lees.py kaart <bestand of map> ...        wat er is: definities met hun type, stellingen met hun naam
  python3 -I tools/lees.py regel <naam of artikel> ...       de volledige tekst van een regel, zoals `Pandvestiging.geldig` of `3:238`
  python3 -I tools/lees.py wet <xml-bestand> <van> [<tot>]   de officiële tekst van die artikelen, per lid

`kaart` laat bewijzen, voorbeelden, uitspraken van stellingen en de rest van lange toelichtingen weg. Reken nooit met een regel die
je alleen op de kaart zag: lees haar eerst met `regel`. Met `--in <bestand of map>` zoekt `regel` alleen daar.
De XML van `wet` haal je op zoals tools/bron_bwb.py laat zien; bewaar haar buiten de repo.
"""
import argparse
import pathlib
import re
import sys
import xml.etree.ElementTree as ET

WORTEL = pathlib.Path(__file__).resolve().parent.parent
KOP = re.compile(r"^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*"
                 r"(def|abbrev|theorem|structure|inductive|class|instance|example)\b[ \t]*([^\s:({\[]*)", re.M)
OVERSLAAN = {"meta-data", "jcis", "brondata", "kop", "lidnr", "li.nr"}


def bestanden(paden):
    for p in map(pathlib.Path, paden):
        if not p.exists():
            sys.exit(f"Bestaat niet: {p}")
        yield from sorted(p.rglob("*.lean")) if p.is_dir() else [p]


def blokken(tekst):
    """Verdeel een bestand in declaraties: (regelnummer, tekst), met toelichting en attributen erbij."""
    begin, blok, diepte = 1, [], 0
    for nr, regel in enumerate(tekst.split("\n"), 1):
        nieuw = diepte == 0 and re.match(r"\S", regel) and not re.match(r"[)}\]⟩|]", regel)
        # Een toelichting of attribuut hoort bij de declaratie die erop volgt.
        if nieuw and blok and not alleen_kop("\n".join(blok)):
            yield begin, "\n".join(blok).rstrip()
            blok = []
        if not blok:
            begin = nr
        blok.append(regel)
        diepte = max(0, diepte + regel.count("/-") - regel.count("-/"))
    if blok:
        yield begin, "\n".join(blok).rstrip()


def alleen_kop(blok):
    """Staat er tot nu toe alleen een toelichting of attribuut?"""
    if blok.startswith("/-!"):
        return False
    rest = re.sub(r"/--.*?-/", "", blok, flags=re.S).strip()
    return not rest or bool(re.fullmatch(r"(?:@\[[^\n]*\]\s*)+", rest))


def zonder_toelichting(blok):
    return re.sub(r"/-.*?-/", "", blok, flags=re.S).strip()


def handtekening(code):
    """Alles vóór de `:=` of de eerste `|` van de definitie zelf; een standaardwaarde tussen haakjes telt niet."""
    diepte = 0
    for i, c in enumerate(code):
        if c in "([{⟨":
            diepte += 1
        elif c in ")]}⟩":
            diepte -= 1
        elif diepte == 0 and (code.startswith(":=", i) or re.match(r"\n\s*\|", code[i:])):
            return code[:i].rstrip()
    return code


def kort(toelichting, lengte):
    t = re.sub(r"\s+", " ", toelichting).strip()
    vet = re.match(r"\*\*(.+?)\*\*", t)
    t = vet[1] if vet else t
    return t if len(t) <= lengte else t[:lengte].rsplit(" ", 1)[0] + " …"


def kaart(paden):
    for f in bestanden(paden):
        print(f"\n# {f}")
        for nr, blok in blokken(f.read_text(encoding="utf-8")):
            tussenkop = re.match(r"/-!\s*##+\s*(.+?)\s*(?:-/|\n)", blok)
            if tussenkop:
                print(f"## {tussenkop[1]}")
            code = zonder_toelichting(blok)
            kop = KOP.search(code)
            if not kop or kop[1] in ("example", "instance"):
                continue
            doc = re.match(r"/--(.*?)-/", blok, re.S)
            uitleg = f" -- {kort(doc[1], 110)}" if doc else ""
            code = re.sub(r"^(?:@\[[^\n]*\]\s*)+", "", code)
            if kop[1] == "theorem":
                print(f"{nr}: theorem {kop[2]}{uitleg}")
            elif kop[1] in ("structure", "inductive", "class"):
                velden = re.sub(r"\n\s*deriving.*", "", re.sub(r"--[^\n]*", "", code), flags=re.S)
                velden = re.sub(r"\s*\n\s*", "; ", velden)
                print(f"{nr}: {velden}{uitleg}")
            else:
                kopregel = re.sub(r"\s+", " ", handtekening(code))
                print(f"{nr}: {kopregel}{uitleg}")


def regel(zoek, waar):
    gevonden = set()
    for f in bestanden(waar):
        tekst = f.read_text(encoding="utf-8")
        if not any(z in tekst or z.rsplit(".", 1)[-1] in tekst for z in zoek):
            continue
        for nr, blok in blokken(tekst):
            code = zonder_toelichting(blok)
            kop = KOP.search(code)
            if not kop:
                continue
            for z in zoek:
                naam = kop[2] == z or kop[2].endswith("." + z)
                if naam or re.search(rf'artikel "{re.escape(z)}"', code):
                    gevonden.add(z)
                    print(f"\n# {f}:{nr}\n{blok}")
                    break
    for z in zoek:
        if z not in gevonden:
            print(f"Niet gevonden: {z}", file=sys.stderr)
    return 0 if len(gevonden) == len(set(zoek)) else 1


def plat(e):
    """De tekst van een element, zonder redactionele gegevens."""
    return (e.text or "") + "".join(("" if c.tag in ("meta-data", "jcis", "brondata") else plat(c)) + (c.tail or "") for c in e)


def schoon(e):
    return re.sub(r"\s+", " ", plat(e)).strip()


def toon(e, inspring=0):
    for c in e:
        if c.tag in OVERSLAAN:
            continue
        nr = c.find("lidnr") if c.tag == "lid" else c.find("li.nr") if c.tag == "li" else None
        if nr is not None:
            print(" " * inspring + schoon(nr))
            toon(c, inspring + 1)
        elif c.tag in ("al", "row", "tussenkop"):
            print(" " * inspring + schoon(c))
        elif len(c):
            toon(c, inspring)
        elif schoon(c):
            print(" " * inspring + schoon(c))


def wet(xml, van, tot):
    def nummer(a):
        return re.sub(r"\s+", " ", a.findtext("kop/nr") or "?").strip()

    artikelen = list(ET.parse(xml).getroot().iter("artikel"))
    nummers = [nummer(a) for a in artikelen]
    kaal = [n.split(":")[-1] for n in nummers]

    def plaats(n):
        for lijst in (nummers, kaal):
            if n in lijst:
                return lijst.index(n)
        sys.exit(f"Artikel {n} staat niet in {xml}")

    i, j = plaats(van), plaats(tot or van)
    if j < i:
        sys.exit(f"Artikel {tot} staat vóór artikel {van}")
    for a, n in zip(artikelen[i:j + 1], nummers[i:j + 1]):
        titel = a.find("kop/titel")
        status = a.get("status")
        print(f"\n## {n}{' ' + schoon(titel) if titel is not None else ''}{f' [{status}]' if status and status != 'goed' else ''}")
        toon(a)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="wat", required=True)
    s.add_parser("kaart").add_argument("paden", nargs="+")
    r = s.add_parser("regel")
    r.add_argument("zoek", nargs="+")
    r.add_argument("--in", dest="waar", action="append")
    w = s.add_parser("wet")
    w.add_argument("xml")
    w.add_argument("van")
    w.add_argument("tot", nargs="?")
    a = p.parse_args()
    if a.wat == "kaart":
        kaart(a.paden)
    elif a.wat == "regel":
        return regel(a.zoek, a.waar or [WORTEL / "Basis", WORTEL / "Wetgeving"])
    else:
        wet(a.xml, a.van, a.tot)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BrokenPipeError:  # bijvoorbeeld door `| head`
        sys.stderr.close()
