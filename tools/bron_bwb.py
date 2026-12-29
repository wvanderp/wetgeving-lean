"""Haal de officiële artikelnummers van rijksregelingen op bij het Basiswettenbestand.

Gebruik:  python3 -I tools/bron_bwb.py [--datum JJJJ-MM-DD] [Sleutel ...]

Voor elke regeling met een BWBR- of BWBV-nummer (verdrag) in Regeling.lean (standaard: alle) schrijft het script
`bron/artikelen.txt`: één nummer per regel, zonder de vervallen artikelen. Regels die met `+`
beginnen blijven staan (zie Kaart/Bestanden.lean). Zonder --datum geldt de `toestand` uit
Regeling.lean, en anders vandaag. Of er een nieuwere versie is, zegt tools/actualiteit.py.
"""
import argparse
import concurrent.futures
import datetime
import pathlib
import re
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

# Windows schrijft naar een pijp anders in de landcodering, en die kent niet elk teken uit een wettekst. De andere scripts
# importeren dit bestand en krijgen het zo ook.
for uitvoer in (sys.stdout, sys.stderr):
    uitvoer.reconfigure(encoding="utf-8")

SRU = "https://zoekservice.overheid.nl/sru/Search?"
# Het Burgerlijk Wetboek heeft per boek een eigen nummer; een artikel heet hier boek:artikel.
BOEKEN = {"BWBR0002656": "1", "BWBR0003045": "2", "BWBR0005291": "3", "BWBR0002761": "4", "BWBR0005288": "5",
          "BWBR0005289": "6", "BWBR0005290": "7", "BWBR0006000": "7A", "BWBR0005034": "8", "BWBR0030068": "10"}


def haal(url):
    for poging in range(5):
        try:
            with urllib.request.urlopen(url, timeout=60) as r:
                return r.read()
        except OSError:
            if poging == 4:
                raise
            time.sleep(2 ** poging)


def toestanden(bwb):
    """Alle toestanden als (begin, eind, XML-locatie); de server geeft soms een onvolledige pagina."""
    uit, start, pogingen = [], 1, 0
    while True:
        q = urllib.parse.urlencode({"operation": "searchRetrieve", "version": "1.2", "x-connection": "BWB",
                                    "maximumRecords": 100, "startRecord": start,
                                    "query": f"dcterms.identifier=={bwb}"})
        x = haal(SRU + q).decode()
        totaal = re.search(r"numberOfRecords>(\d+)<", x)
        rs = re.findall(r"geldigheidsperiode_startdatum>([\d-]+)<.*?geldigheidsperiode_einddatum>([\d-]+)<"
                        r".*?locatie_toestand>([^<]+)<", x, re.S)
        if totaal and len(rs) == min(100, int(totaal[1]) - start + 1):
            uit += rs
            start += 100
            if start > int(totaal[1]):
                return uit
        else:
            pogingen += 1
            if pogingen > 5:
                raise ConnectionError(f"{bwb}: het register antwoordt onvolledig")
            time.sleep(pogingen)


def toestand(bwb, datum):
    """De startdatum en de XML-locatie van de toestand die op `datum` gold."""
    raak = [(b, u) for b, e, u in toestanden(bwb) if b <= datum <= e]
    if not raak:
        raise LookupError(f"{bwb}: geen toestand op {datum}")
    return raak[-1]


def nummers(xml):
    uit = []
    for a in ET.fromstring(xml).iter("artikel"):
        if a.get("status") == "vervallen":
            continue
        nr = a.find("kop/nr")
        n = "".join(nr.itertext()).strip().rstrip(".") if nr is not None else ""
        n = n or (a.get("label") or "").replace("Artikel", "").strip()
        if n and n not in uit:
            uit.append(n)
    return uit


def verwerk(map_, ids, datum):
    kop, uit = [], []
    for i in sorted(ids, key=lambda i: (len(BOEKEN.get(i, "")), BOEKEN.get(i, ""))):
        begin, url = toestand(i, datum)
        kop.append(f"# {i}, toestand van {begin}")
        for n in nummers(haal(url)):
            n = f"{BOEKEN[i]}:{n}" if len(ids) > 1 else n
            if n not in uit:
                uit.append(n)
    doel = map_ / "bron" / "artikelen.txt"
    extra = [r for r in doel.read_text(encoding="utf-8").splitlines() if r.startswith("+")] if doel.exists() else []
    doel.parent.mkdir(exist_ok=True)
    doel.write_text("\n".join(kop + extra + uit) + "\n", encoding="utf-8", newline="\n")
    return f"{map_.name}: {len(uit)} artikelen ({'; '.join(k[2:] for k in kop)})"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--datum")
    p.add_argument("sleutels", nargs="*")
    a = p.parse_args()
    werk = {}
    for r in sorted(pathlib.Path("Wetgeving").rglob("Regeling.lean")):
        ids = re.findall(r'"(BWB[RV]\d+)"', r.read_text(encoding="utf-8"))
        if ids and (not a.sleutels or r.parent.name in a.sleutels):
            t = re.search(r'toestand := some "([\d-]+)"', r.read_text(encoding="utf-8"))
            werk[r.parent] = ids, a.datum or (t[1] if t else datetime.date.today().isoformat())
    for s in set(a.sleutels) - {m.name for m in werk}:
        print(f"{s}: geen map met een BWBR- of BWBV-nummer", file=sys.stderr)
    mis = 0
    with concurrent.futures.ThreadPoolExecutor(4) as ex:
        taken = {ex.submit(verwerk, m, i, d): m for m, (i, d) in werk.items()}
        for t in concurrent.futures.as_completed(taken):
            try:
                print(t.result(), flush=True)
            except Exception as e:
                mis = 1
                print(f"{taken[t].name}: {e}", file=sys.stderr)
    return mis


if __name__ == "__main__":
    sys.exit(main())
