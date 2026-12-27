"""Loop de verkeerde verwijzingen na in de officiële tekst.

Gebruik:  python3 -I tools/verwijzingen.py [--lengte N] [Sleutel ...]

Toont bij elke `verkeerdeVerwijzing` (Basis/VerkeerdeVerwijzing.lean) de tekst van de plaats, van wat er staat en van wat
is bedoeld, in de versie die wij hebben gelezen. Zegt ook of een genoemd lid of onderdeel bestaat (`lake exe wetgeving
controleer` kent alleen artikelnummers), en of de foute verwijzing nog op haar plaats staat. De uitkomst is 1 als er iets
niet klopt; de regels met `!!` zeggen wat.
Alleen voor regelingen uit het Basiswettenbestand.
"""
import argparse
import pathlib
import re
import sys
import xml.etree.ElementTree as ET

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import actualiteit as act  # noqa: E402

TELWOORDEN = ("eerste tweede derde vierde vijfde zesde zevende achtste negende tiende elfde twaalfde dertiende veertiende "
              "vijftiende").split()
BOEK = {v: k for k, v in act.bwb.BOEKEN.items()}


def tekst(e):
    return re.sub(r"\s+", " ", " ".join(e.itertext())).strip()


class Bron:
    """De artikelen van een regeling, elk als XML-element."""

    def __init__(self, r):
        self.r, self.per_id = r, {}

    def laad(self, i):
        if i not in self.per_id:
            dag = self.r.uit("toestand") or act.VANDAAG
            in_cache = sorted(act.CACHE.glob(f"{i}_{dag}_*.xml"))
            if in_cache:
                xml = in_cache[-1].read_bytes()
            else:
                xml = act.haal_vast([t for t in sorted(act.bwb.toestanden(i)) if t[0] <= dag <= t[1]][-1][2])
            uit = self.per_id[i] = {}
            for a in ET.fromstring(xml).iter("artikel"):
                nr = a.find("kop/nr")
                n = "".join(nr.itertext()).strip().rstrip(".") if nr is not None else ""
                n = n or (a.get("label") or "").replace("Artikel", "").strip()
                if n and a.get("status") != "vervallen":
                    uit.setdefault(self.r.norm(n), a)
        return self.per_id[i]

    def zoek(self, doel):
        """(bestaat, tekst) van een bepaling; `None` als dit script het niet kan zien."""
        _, artikel, lid, onder = doel
        if not self.r.id.startswith("BWB") or artikel.startswith("bijlage"):
            return None, "(kijk met de hand)"
        i, nr = self.r.id, artikel
        if len(self.r.ids) > 1:
            boek, _, nr = artikel.partition(":")
            i = BOEK.get(boek, i)
        e = self.laad(i).get(self.r.norm(nr))
        if e is None:
            return False, "artikel bestaat niet of is vervallen"
        if lid:
            if not e.findall("lid") and e.find(".//table") is not None:
                return None, "(het artikel is een tabel; kijk met de hand)"
            leden = {"".join(x.find("lidnr").itertext()).strip().rstrip("."): x for x in e.findall("lid") if x.find("lidnr") is not None}
            if lid not in leden:
                return False, f"lid bestaat niet; het artikel heeft {len(leden)} leden"
            e = leden[lid]
        if onder:
            punten = [x for x in e.iter("li") if (x.findtext("li.nr") or "").strip().rstrip(".") == onder.rstrip(".")]
            if not punten:
                return False, "onderdeel bestaat niet"
            e = punten[0]
        return True, tekst(e)


def noemt(t, plaats, doel):
    """Staat de verwijzing zo in de tekst? Binnen het eigen artikel noemt de wet alleen het lid of het onderdeel."""
    regeling, artikel, lid, onder = doel
    nr = artikel.split(":", 1)[1] if re.match(r"\d+A?:", artikel) and artikel not in t else artikel
    # De bron zet soms een spatie in een nummer: "539 u".
    if re.search(r"(?<![\w.:])" + r"\s?".join(map(re.escape, nr.replace(" ", ""))) + r"(?![\w:]|\.\d)", t):
        return True
    if regeling or artikel != plaats[1]:
        return False
    woord = TELWOORDEN[int(lid) - 1] if lid and int(lid) <= len(TELWOORDEN) else None
    vorig = bool(lid and plaats[2]) and int(plaats[2]) == int(lid) + 1 and "vorige lid" in t
    return vorig or bool(woord and re.search(rf"\b{woord}\b", t)) or bool(not lid and onder and f"onder {onder}" in t)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--lengte", type=int, default=300)
    p.add_argument("sleutels", nargs="*")
    a = p.parse_args()
    rs = {f.parent.name: act.Regeling(f) for f in sorted(pathlib.Path("Wetgeving").rglob("Regeling.lean"))}
    bronnen = {s: Bron(r) for s, r in rs.items()}
    mis = 0
    for s in a.sleutels or rs:
        for f in rs[s].fouten:
            plaats, staat, bedoeld, vanaf = f
            print("\n" + act.fouttekst(s, f))
            bestaat, t = bronnen[s].zoek(plaats)
            weg = [d for d in staat if not noemt(t, plaats, d)] if bestaat and not vanaf else []
            if weg:
                mis += 1
                print("  !! staat niet (meer) zo in de tekst: " + " en ".join(map(act.doeltekst, weg)))
            for kop, ds in (("plaats", [plaats]), ("staat", staat), ("bedoeld", bedoeld if isinstance(bedoeld, list) else [])):
                for d in ds:
                    bestaat, t = bronnen[d[0] or s].zoek(d)
                    # Wat er staat, mag ontbreken: dat is juist de fout. Een verwijzing van straks staat nog niet in de tekst.
                    fout = bestaat is False and kop != "staat" and not vanaf
                    mis += fout
                    print(f"  {'!! ' if fout else ''}{kop} {act.doeltekst(d)}: {t[:a.lengte]}{'…' if len(t) > a.lengte else ''}")
    print(f"\n{mis} keer klopt er iets niet.")
    return 1 if mis else 0


if __name__ == "__main__":
    sys.exit(main())
