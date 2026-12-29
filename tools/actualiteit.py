"""Vergelijk elke regeling met het officiële register van vandaag en schrijf de todolijst ACTUEEL.md.

Gebruik:  python3 -I tools/actualiteit.py              schrijf alleen ACTUEEL.md
          python3 -I tools/actualiteit.py --bijwerk    werk ook de regelingen bij waar dat zonder nakijken kan

Per regeling (BWB, CVDR en EUR-Lex) staat in ACTUEEL.md of zij is vervallen, welke artikelen anders zijn dan in de
versie die wij hebben gelezen, welke nieuwe artikelen nog niet gelden, en welke wijziging al vaststaat maar nog niet
geldt. Daaronder staan de wetten en Nissewaardse regelingen die sinds het begin van dit project nieuw zijn.

Met --bijwerk schrijft het script in Regeling.lean:
  vervallen   de eerste dag waarop de regeling niet meer gold; daarmee is zij gemarkeerd
  toestand    de nieuwe versie, maar alleen als geen artikel of bijlage waarover een regel gaat of dat onze toelichting
              noemt, anders luidt
Het verandert nooit een regel of een bewijs. Zet na het nakijken van een gewijzigde regeling zelf de `toestand` (BWB)
of `bron` (CVDR, EUR-Lex) op de nieuwe versie; dan verdwijnt zij uit de lijst.

Opgehaalde teksten blijven in .lake/bron-cache staan: een gepubliceerde toestand verandert niet meer.
"""
import argparse
import concurrent.futures
import datetime
import json
import pathlib
import re
import sys
import time
import urllib.parse
import xml.etree.ElementTree as ET

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import bron_bwb as bwb  # noqa: E402

VANDAAG = datetime.date.today().isoformat()
# De eerste peildatum van dit project. Wat daarna voor het eerst gold, is nieuw.
BEGIN = "2024-02-09"
OPEN = "9999-12-31"
CACHE = pathlib.Path(".lake/bron-cache")
EU = "https://publications.europa.eu/webapi/rdf/sparql?"
# Een wet die andere wetten wijzigt, nummert haar artikelen met Romeinse cijfers: I, IIa, III.
ROMEINS = re.compile(r"[IVXLC]+[a-z]*")


def haal_vast(url):
    """Een document dat niet meer verandert, uit de cache of van de server."""
    f = CACHE / url.split("/")[-1]
    if not f.exists():
        inhoud = bwb.haal(url)
        CACHE.mkdir(parents=True, exist_ok=True)
        tijdelijk = f.with_suffix(".deel")
        tijdelijk.write_bytes(inhoud)
        tijdelijk.replace(f)
    return f.read_bytes()


def sru(register, vraag, start=1, aantal=100):
    """Het aantal treffers en de records van één pagina; de server geeft soms een onvolledige pagina."""
    q = urllib.parse.urlencode({"operation": "searchRetrieve", "version": "1.2", "x-connection": register,
                                "maximumRecords": aantal, "startRecord": start, "query": vraag})
    for poging in range(6):
        x = bwb.haal(bwb.SRU + q).decode()
        n = re.search(r"numberOfRecords>(\d+)<", x)
        rs = re.findall(r"<record>.*?</record>", x, re.S)
        if n and len(rs) == max(0, min(aantal, int(n[1]) - start + 1)):
            return int(n[1]), rs
        time.sleep(poging + 1)
    raise ConnectionError(f"het register {register} antwoordt onvolledig op: {vraag}")


def alles(ex, register, vraag):
    n, rs = sru(register, vraag)
    for _, r in ex.map(lambda s: sru(register, vraag, s), range(101, n + 1, 100)):
        rs += r
    return rs


def veld(record, naam):
    m = re.search(rf"[:<]{naam}>([^<]*)<", record)
    return m[1].strip().replace("&amp;", "&") if m else ""


# --- teksten vergelijken ---

def plat(el, zonder=()):
    """De tekst van een element, zonder metagegevens en zonder de elementen in `zonder`."""
    uit = []

    def loop(e):
        if e.tag.split("}")[-1] in ("meta-data", "redactie", *zonder):
            return
        uit.append(e.text or "")
        for k in e:
            loop(k)
            uit.append(k.tail or "")
    loop(el)
    return re.sub(r"\s+", "", "".join(uit))


class Artikelen(dict):
    """Tekst per artikelnummer; `straks` zijn de nummers die in de tekst staan maar nog niet gelden, met hun datum."""

    def __init__(self):
        super().__init__()
        self.straks = {}

    def update(self, ander):
        super().update(ander)
        self.straks.update(ander.straks)


def artikelen(xml, voor=""):
    """De artikelen, en de tekst van alle bijlagen samen. Vervallen artikelen tellen niet mee.

    Het Basiswettenbestand geeft een artikel dat nog niet geldt `status="nogniet"`, met in `inwerking` de datum als die
    vaststaat. CVDR kent dat niet."""
    uit, bijlagen = Artikelen(), ""
    for a in ET.fromstring(xml).iter():
        tag = a.tag.split("}")[-1]
        if tag == "bijlage":
            bijlagen += plat(a)
        if tag != "artikel" or a.get("status") == "vervallen":
            continue
        kop = next((k for k in a if k.tag.split("}")[-1] == "kop"), None)
        nr = next((k for k in kop if k.tag.split("}")[-1] == "nr"), None) if kop is not None else None
        n = "".join(nr.itertext()).strip().rstrip(".") if nr is not None else ""
        n = n or (a.get("label") or "").replace("Artikel", "").strip()
        if n:
            uit[voor + n] = uit.get(voor + n, "") + plat(a)
            if a.get("status") == "nogniet":
                uit.straks[voor + n] = a.get("inwerking") or ""
    return uit, bijlagen


def verschil(oud, nieuw):
    (a, ba), (b, bb) = oud, nieuw
    # Een artikel dat er al stond en intussen in werking trad, is ook gewijzigd.
    return {"gewijzigd": [n for n in b if n in a and (a[n] != b[n] or n in a.straks and n not in b.straks)],
            "nieuw": [n for n in b if n not in a and n not in b.straks],
            "straks": [n + (f" (vanaf {b.straks[n]})" if b.straks[n] else "") for n in b if n not in a and n in b.straks],
            "vervallen": [n for n in a if n not in b], "bijlage": ba != bb, "onbekend": not a or not b,
            "gezien": {Regeling.norm(n) for n in a}}


# --- de regelingen in dit project ---

# Elk attribuut, ook over meer regels; een haakje in een tekst sluit het niet af.
ATTRIBUUT = re.compile(r'(?:@|\battribute\s*)\[((?:[^\]"]|"[^"]*")*)\]')
LABEL = re.compile(r'\bartikel\s+"([^"]+)"')


def labels(lean):
    """De nummers van alle `@[artikel "…"]` in Leantekst, ook als er meer in één attribuut staan."""
    return [n for a in ATTRIBUUT.findall(lean) for n in LABEL.findall(a)]


# Een verwijzing in de wettekst die niet klopt (Basis/VerkeerdeVerwijzing.lean), als attribuut of als commando.
DOEL = r'(?:([A-Z]\w*)\s+)?"([^"]+)"(?:\s+lid\s+(\d+))?(?:\s+onder\s+"([^"]+)")?'
_D = re.sub(r"\((?!\?)", "(?:", DOEL)
DOELEN = rf"{_D}(?:\s+en\s+{_D})*"
FOUT = re.compile(rf'\bverkeerdeVerwijzing\s+in\s+({_D}),\s*staat\s+({DOELEN}),\s*bedoeld\s+(onbekend|geen|{DOELEN})'
                  r'(?:\s+vanaf\s+"([\d-]+)")?')


def fouten(lean):
    """Elke `verkeerdeVerwijzing` in Leantekst: (plaats, staat, bedoeld, vanaf). Een doel is (regeling, artikel, lid, onder);
    `bedoeld` is een lijst, of "onbekend" of "geen"."""
    lean = re.sub(r"/-.*?-/", "", lean, flags=re.S)
    return [(re.findall(DOEL, p)[0], re.findall(DOEL, s), b if b in ("onbekend", "geen") else re.findall(DOEL, b), v)
            for p, s, b, v in FOUT.findall(lean)]


def doeltekst(d):
    r, a, lid, onder = d
    return (f"{r} " if r else "") + a + (f" lid {lid}" if lid else "") + (f" onder {onder}" if onder else "")


def fouttekst(sleutel, f):
    """Zoals `lake exe wetgeving verwijzingen --kort` haar schrijft."""
    p, s, b, v = f
    en = lambda ds: " en ".join(map(doeltekst, ds))  # noqa: E731
    return f"{sleutel} {doeltekst(p)}: staat {en(s)}; bedoeld {b if isinstance(b, str) else en(b)}" + (f"; vanaf {v}" if v else "")


NR = r"(?:[A-Z][a-z]? )?\d+[a-z]*(?:[.:]\d+[a-z]*)*"

class Regeling:
    def __init__(self, bestand):
        self.map, self.bestand, self.sleutel = bestand.parent, bestand, bestand.parent.name
        self.tekst = t = bestand.read_text(encoding="utf-8")
        self.id = self.uit("id") or ""
        self.ids = [self.id] + re.findall(r'"([^"]+)"', (re.search(r"overigeIds := \[([^]]*)\]", t) or ["", ""])[1])
        self.bron, self.gemarkeerd = self.uit("bron") or "", self.uit("vervallen")
        lijst = self.map / "bron" / "artikelen.txt"
        self.lijst = lijst if lijst.exists() else None
        kop = re.findall(r"^# \S+, toestand van ([\d-]+)", lijst.read_text(encoding="utf-8"), re.M) if self.lijst else []
        # Beslaat een map meer documenten, dan geldt per document de versie van de begindatum.
        self.gelezen = self.uit("toestand") if len(self.ids) == 1 else (self.uit("toestand") or BEGIN)
        self.gelezen = self.gelezen or (kop[0] if len(kop) == 1 else VANDAAG)
        lean = "\n".join(p.read_text(encoding="utf-8") for p in self.map.rglob("*.lean") if p != bestand)
        self.regels = {self.norm(n) for n in labels(lean)}
        self.fouten = fouten(lean)
        # Per eigen artikel de verkeerde verwijzingen die erin staan of ernaar wijzen; `koppel_fouten` voegt die uit andere toe.
        self.raakvlak = {}
        # Ook een definitie zonder tag kan een artikel vastleggen: art2_29_lid1_…
        self.namen = set(re.findall(r"(?:def|theorem|structure|inductive|abbrev)\s+(?:\w+\.)*[aA]rt(\w+)", lean))
        # Of een toelichting noemt het: "art. 3, 4 en 8".
        self.genoemd = {self.norm(n) for xs in re.findall(
            rf"\b[Aa]rt(?:\.|ikel(?:en)?)\s+({NR}(?:(?:,| en| of|–| tot en met)\s*{NR})*)", lean) for n in re.findall(NR, xs)}
        self.noemt_bijlage = "ijlage" in lean
        self.fout = self.einde = self.nieuw = self.uitgewerkt = None
        self.verschil, self.toekomst = None, []

    def uit(self, naam):
        m = re.search(rf'\b{naam} := some "([^"]+)"', self.tekst)
        return m[1] if m else None

    @staticmethod
    def norm(nr):
        return re.sub(r"[.: ]", ":", nr).lower()

    def heeft_regel(self, nr):
        n = self.norm(nr)
        naam = n.replace(":", "_")
        # `art1_1` is in een wet met nummers als 1:1 niet artikel 1.
        los = ":" in n or not any(":" in x for x in self.regels)
        return n in self.regels or los and any(re.match(rf"{re.escape(naam)}(_|$)", x.lower()) for x in self.namen)

    def raakt(self):
        """Gewijzigde of vervallen artikelen waarover hier een regel gaat."""
        v = self.verschil
        return [n for n in v["gewijzigd"] + v["vervallen"] if self.heeft_regel(n)] if v else []

    def noemt(self):
        """Gewijzigde artikelen die onze toelichting noemt, zonder dat een regel het label draagt."""
        v = self.verschil
        return [n for n in v["gewijzigd"] + v["vervallen"] if self.norm(n) in self.genoemd and not self.heeft_regel(n)]

    def verwijzingen(self):
        """Verkeerde verwijzingen waarvan een betrokken artikel is gewijzigd: misschien is de fout hersteld, of schoof zij op."""
        v = self.verschil
        return sorted({f for n in v["gewijzigd"] + v["vervallen"] + v["nieuw"] for f in self.raakvlak.get(self.norm(n), ())}) if v else []

    def onvindbaar(self):
        """Artikelen met een regel die niet als artikel in de bron staan; daarover weet het script niets."""
        return sorted(self.regels - self.verschil["gezien"]) if self.verschil else []

    def nakijken(self):
        v = self.verschil
        return bool(v) and (v["onbekend"] or bool(self.raakt()) or bool(self.noemt()) or bool(self.onvindbaar())
                            or bool(self.verwijzingen())
                            or (v["bijlage"] and self.noemt_bijlage))

    def link(self, versie=None):
        if self.id.startswith("BWB"):
            return f"https://wetten.overheid.nl/{self.id}/{versie or VANDAAG}"
        if self.id.startswith("CVDR"):
            return f"https://lokaleregelgeving.overheid.nl/{self.id}" + (f"/{versie}" if versie else "")
        return f"https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:{versie or self.id.split(':')[-1]}"


MAANDEN = "januari februari maart april mei juni juli augustus september oktober november december".split()
EINDDATUM = re.compile(rf"(?:geldt|geldig|van kracht)[^.;]{{0,60}} tot en met (\d+) ({'|'.join(MAANDEN)}) (\d{{4}})")


def koppel_fouten(rs):
    """Meld elke verkeerde verwijzing bij alle regelingen waarvan zij een artikel noemt."""
    op = {r.sleutel: r for r in rs}
    for r in rs:
        for f in r.fouten:
            p, s, b, _ = f
            for regeling, artikel, _, _ in [p, *s, *(b if isinstance(b, list) else [])]:
                doel = op.get(regeling or r.sleutel)
                if doel:
                    doel.raakvlak.setdefault(doel.norm(artikel), set()).add(fouttekst(r.sleutel, f))


def volgende_dag(d):
    return (datetime.date.fromisoformat(d) + datetime.timedelta(1)).isoformat()


def bekijk_bwb(r):
    oud, nieuw, versies, eindes = (Artikelen(), ""), (Artikelen(), ""), [], []
    anders = False
    for i in r.ids:
        ts = sorted(bwb.toestanden(i))
        toen = [t for t in ts if t[0] <= r.gelezen <= t[1]]
        nu = [t for t in ts if t[0] <= VANDAAG <= t[1]]
        if not toen:
            raise LookupError(f"{i}: geen toestand op {r.gelezen}")
        if len(r.ids) == 1:
            r.gelezen = toen[-1][0]
        eindes.append(max(t[1] for t in ts))
        r.toekomst += sorted({t[0] for t in ts if t[0] > VANDAAG} - set(r.toekomst))
        if not nu:
            continue
        versies.append(nu[-1][0])
        voor = f"{bwb.BOEKEN[i]}:" if len(r.ids) > 1 else ""
        if nu[-1][2] != toen[-1][2]:
            anders = True
        elif len(r.ids) == 1:
            continue
        # Van een ongewijzigd boek moeten de nummers wel bekend zijn, anders lijken zij onvindbaar.
        for doel, t in ((oud, toen[-1]), (nieuw, nu[-1])):
            a, b = artikelen(haal_vast(t[2]), voor)
            doel[0].update(a)
            if doel is oud:
                oud = (oud[0], oud[1] + b)
            else:
                nieuw = (nieuw[0], nieuw[1] + b)
    einde = max(eindes)
    if einde != OPEN:
        r.einde = volgende_dag(einde)
    if anders:
        r.nieuw, r.verschil = max(versies), verschil(oud, nieuw)


def bekijk_cvdr(r):
    for i in r.ids:
        # Bij `overigeIds` staat de gelezen versie in de toelichting van Regeling.lean; zonder vermelding is dat versie 1.
        m = re.search(rf"{i}/(\d+)", r.bron if i == r.id else r.tekst)
        n = gelezen = int(m[1]) if m else 1
        versies, mis = {}, 0
        while mis < 3:
            _, rs = sru("cvdr", f"identifier=={i}_{n}")
            if rs:
                versies[n] = veld(rs[-1], "inwerkingtredingDatum"), veld(rs[-1], "uitwerkingtredingDatum") or OPEN, \
                    veld(rs[-1], "publicatieurl_xml")
            mis = 0 if rs else mis + 1
            n += 1
        if gelezen not in versies:
            raise LookupError(f"{i}/{gelezen} staat niet in het register")
        # De datum van uitwerkingtreding is hier de eerste dag waarop de versie niet meer geldt.
        nu = [v for v, (b, e, _) in versies.items() if b <= VANDAAG < e]
        r.toekomst += [b for b, _, _ in versies.values() if b > VANDAAG]
        einde = max(e for _, e, _ in versies.values())
        if i == r.id and einde != OPEN:
            r.einde = einde
        if nu and i == r.id:
            tekst = " ".join(ET.fromstring(haal_vast(versies[nu[-1]][2])).itertext())
            dagen = [f"{j}-{MAANDEN.index(m) + 1:02}-{int(d):02}" for d, m, j in EINDDATUM.findall(tekst)]
            if dagen and max(dagen) < VANDAAG:
                r.uitgewerkt = max(dagen)
        if nu and nu[-1] != gelezen:
            r.nieuw, r.gelezen = f"versie {nu[-1]}", f"versie {gelezen}"
            r.verschil = verschil(artikelen(haal_vast(versies[gelezen][2])), artikelen(haal_vast(versies[nu[-1]][2])))


def bekijk_eu(rs):
    if not rs:
        return
    waarden = " ".join(f'"{r.id[6:]}"^^<http://www.w3.org/2001/XMLSchema#string>' for r in rs)
    vraag = f"""PREFIX cdm: <http://publications.europa.eu/ontology/cdm#> SELECT DISTINCT ?c ?f ?e ?i ?k WHERE {{
      VALUES ?c {{ {waarden} }} ?w cdm:resource_legal_id_celex ?c .
      OPTIONAL {{ ?w cdm:resource_legal_in-force ?f }} OPTIONAL {{ ?w cdm:resource_legal_date_end-of-validity ?e }}
      OPTIONAL {{ ?w cdm:resource_legal_date_entry-into-force ?i }}
      OPTIONAL {{ ?x cdm:act_consolidated_consolidates_resource_legal ?w . ?x cdm:resource_legal_id_celex ?k }} }}"""
    x = json.loads(bwb.haal(EU + urllib.parse.urlencode({"query": vraag, "format": "application/sparql-results+json"})))
    rijen = [{k: v["value"] for k, v in b.items()} for b in x["results"]["bindings"]]
    for r in rs:
        mijn = [b for b in rijen if b["c"] == r.id[6:]]
        if not mijn:
            r.fout = "niet gevonden bij EUR-Lex"
            continue
        # Een einddatum naast "in werking" gaat over een deel van de tekst, niet over het geheel.
        einde = max((b["e"] for b in mijn if "e" in b), default=OPEN)
        if einde != OPEN and (einde > VANDAAG or all(b.get("f") in ("0", "false") for b in mijn)):
            r.einde = einde
        m = re.search(r"0\d{4}[A-Z]\d{4}-(\d{8})", r.bron)
        # De consolidatie van vóór de inwerkingtreding is de oorspronkelijke tekst.
        begin = min((b["i"] for b in mijn if b.get("i", "") > "1900"), default="")
        gelezen = m[1] if m else begin.replace("-", "")
        r.gelezen = f"geconsolideerd {gelezen}" if m else "oorspronkelijke tekst"
        # Een consolidatie van de wet zelf heet als de wet, met een 0 vooraan; de andere zijn van teksten die zij wijzigt.
        ks = sorted(b["k"] for b in mijn if b.get("k", "").startswith("0" + r.id[7:]))
        nu = [k for k in ks if gelezen < k[-8:] <= VANDAAG.replace("-", "")]
        if nu:
            r.nieuw = nu[-1]
            r.verschil = {"gewijzigd": [], "nieuw": [], "straks": [], "vervallen": [], "bijlage": False, "onbekend": True,
                          "gezien": r.regels}


def bekijk(r):
    try:
        if r.id.startswith("BWB"):
            bekijk_bwb(r)
        elif r.id.startswith("CVDR"):
            bekijk_cvdr(r)
        elif not r.id.startswith("CELEX"):
            r.fout = "geen register met versies; kijk met de hand"
    except OSError:
        # Een storing zegt niets over de regeling: stop, en laat de oude lijst staan.
        raise
    except Exception as e:
        r.fout = f"{type(e).__name__}: {e}"
    return r


# --- nieuwe regelingen ---

def nieuwe_wetten(ex, bekend):
    """Wetten en rijkswetten die na BEGIN voor het eerst golden: (sinds, titel, nummer, wijzigt alleen andere wetten)."""
    vragen = [(s, d) for s in ("wet", "rijkswet") for d in (BEGIN, VANDAAG)]
    with concurrent.futures.ThreadPoolExecutor(len(vragen)) as tegelijk:
        lijsten = list(tegelijk.map(lambda v: alles(
            ex, "BWB", f"dcterms.type=={v[0]} and overheidbwb.geldigheidsdatum=={v[1]}"), vragen))
    oud = {veld(x, "identifier") for (_, d), xs in zip(vragen, lijsten) if d == BEGIN for x in xs}
    nu = {veld(x, "identifier"): x for (_, d), xs in zip(vragen, lijsten) if d == VANDAAG for x in xs}

    bewaard = CACHE / "wetten.json"
    al = json.loads(bewaard.read_text(encoding="utf-8")) if bewaard.exists() else {}

    def rij(i):
        if i not in al:
            ts = sorted(bwb.toestanden(i))
            a, _ = artikelen(haal_vast(ts[-1][2]))
            al[i] = ts[0][0], bool(a) and all(ROMEINS.fullmatch(n) for n in a)
        eerste, wijzigt = al[i]
        return None if eerste <= BEGIN else (eerste, veld(nu[i], "title"), i, wijzigt)
    uit = sorted(filter(None, ex.map(rij, nu.keys() - oud - bekend)), reverse=True)
    CACHE.mkdir(parents=True, exist_ok=True)
    bewaard.write_text(json.dumps(al), encoding="utf-8", newline="\n")
    return uit


def nieuw_lokaal(ex, bekend):
    uit = {}
    for x in alles(ex, "cvdr", f"dcterms.creator==Nissewaard and overheidrg.inwerkingtredingDatum>{BEGIN}"):
        i, _, versie = veld(x, "identifier").partition("_")
        if versie == "1" and i not in bekend and (veld(x, "uitwerkingtredingDatum") or OPEN) > VANDAAG:
            # "Besluit van het college …, houdende … (Korte naam)" heet hier Korte naam.
            titel = veld(x, "title")
            kort = re.search(r"\(([A-Z][^()]{12,})\)$", titel)
            uit[i] = veld(x, "inwerkingtredingDatum"), kort[1] if kort else titel, i, "CVDR639813" in x or bool(
                re.search(r"plaatselijke verordening|\bAPV\b", x))
    return sorted(uit.values(), reverse=True)


# --- schrijven ---

def zet(r, naam, waarde):
    """Zet een veld in Regeling.lean; een nieuw veld komt na `id` of `overigeIds`."""
    regel = f'  {naam} := some "{waarde}"\n'
    t, n = re.subn(rf'^  {naam} := .*\n', regel, r.tekst, count=1, flags=re.M)
    if not n:
        na = "overigeIds" if "overigeIds :=" in t else "id"
        t = re.sub(rf"^(  {na} := .*\n)", lambda m: m[1] + regel, t, count=1, flags=re.M)
    if t != r.tekst:
        r.tekst = t
        r.bestand.write_text(t, encoding="utf-8", newline="\n")


def werk_bij(r):
    """Markeer wat is vervallen en neem een nieuwe versie over waarin geen van onze regels is geraakt."""
    if r.einde and r.einde <= VANDAAG:
        zet(r, "vervallen", r.einde)
    if not r.id.startswith("BWB"):
        return None
    if r.uit("toestand") is None:
        zet(r, "toestand", r.gelezen)
    if not r.verschil or r.nakijken():
        return None
    oud = r.gelezen
    zet(r, "toestand", r.nieuw)
    if r.bron.startswith("https://wetten.overheid.nl/"):
        zet(r, "bron", r.link(r.nieuw))
    lees = r.map / "README.md"
    if lees.exists():
        t = lees.read_text(encoding="utf-8")
        n = re.sub(rf"^({r.id}, toestand van ){oud}, \[brontekst\]\([^)]*\)",
                   lambda m: f"{m[1]}{r.nieuw}, [brontekst]({r.link(r.nieuw)})", t, flags=re.M)
        if n != t:
            lees.write_text(n, encoding="utf-8", newline="\n")
    if r.lijst:
        bwb.verwerk(r.map, r.ids, r.nieuw)
    r.verschil = None
    return f"{r.sleutel}: {oud} → {r.nieuw}"


def verslag(rs, wetten, lokaal, gebruikers, peildatum, onderzoek):
    actueel = [r for r in rs if not r.fout and not r.verschil and not (r.einde and r.einde <= VANDAAG)]
    vervallen = sorted((r for r in rs if r.einde and r.einde <= VANDAAG), key=lambda r: r.sleutel)
    nakijken = sorted((r for r in rs if r.verschil and r not in vervallen and r.nakijken()), key=lambda r: r.sleutel)
    vrij = sorted((r for r in rs if r.verschil and r not in vervallen and not r.nakijken()), key=lambda r: r.sleutel)
    straks = sorted((min(r.toekomst + ([r.einde] if r.einde and r.einde > VANDAAG else [])), r.sleutel, r) for r in rs
                    if r.toekomst or (r.einde and r.einde > VANDAAG))
    u = ["# Actualiteit", "",
         "Geschreven door `python3 -I tools/actualiteit.py`; niet met de hand bewerken.", "",
         f"Vergeleken met de officiële registers op {VANDAAG}. De peildatum in `Basis/Looptijd.lean` is {peildatum}.", "",
         "| Stand | Regelingen |", "|---|---:|", f"| actueel | {len(actueel)} |", f"| gewijzigd, regels nakijken | {len(nakijken)} |",
         f"| gewijzigd, onze regels niet geraakt | {len(vrij)} |", f"| vervallen | {len(vervallen)} |",
         f"| niet vergeleken | {sum(bool(r.fout) for r in rs)} |", ""]
    u += ["## Gewijzigd: regels nakijken", "",
          "Lees de nieuwe tekst, herstel de regels en zet daarna `toestand` of `bron` in Regeling.lean op de nieuwe versie.", ""]
    for r in nakijken:
        v, raak = r.verschil, r.raakt()
        doel = r.link(r.nieuw.removeprefix("versie "))
        u.append(f"- [ ] **{r.sleutel}**: {r.gelezen} → [{r.nieuw}]({doel})")
        if v["onbekend"]:
            u.append("  - vergelijk de teksten met de hand")
        for kop, xs in (("artikelen met een regel, gewijzigd", [n for n in v["gewijzigd"] if n in raak]),
                        ("artikelen met een regel, nu vervallen", [n for n in v["vervallen"] if n in raak]),
                        ("gewijzigd en genoemd in onze toelichting", r.noemt()),
                        ("met de hand vergelijken, niet als artikel in de bron", [] if v["onbekend"] else r.onvindbaar()),
                        ("nieuwe artikelen", v["nieuw"]),
                        ("nieuw in de tekst, nog niet in werking", v["straks"])):
            if xs:
                u.append(f"  - {kop}: " + ", ".join(xs))
        for f in r.verwijzingen():
            u.append(f"  - verkeerde verwijzing, misschien hersteld: {f}")
        rest = len(v["gewijzigd"]) + len(v["vervallen"]) - len(raak) - len(r.noemt())
        if rest:
            u.append(f"  - zonder regel, gewijzigd of vervallen: {rest}")
        if v["bijlage"]:
            u.append("  - een bijlage is gewijzigd")
    if vrij:
        u += ["", "## Gewijzigd: onze regels niet geraakt", "", "`--bijwerk` neemt deze versies over.", ""]
        u += [f"- [ ] {r.sleutel}: {r.gelezen} → {r.nieuw}" for r in vrij]
    u += ["", "## Vervallen", "", "Deze regelingen gelden niet meer. Zij blijven staan voor oude gevallen en verwijzingen. Een geldende "
          "regeling die er nog op steunt, moet worden nagekeken: is er een opvolger, of verwijst de tekst zelf nog zo? Zonder vakje: "
          f"al vervallen vóór {BEGIN}, of nergens meer gebruikt.", ""]
    for r in rs:
        if r.uitgewerkt and r not in vervallen:
            u.append(f"- [ ] **{r.sleutel}**: het register noemt geen einde, maar de tekst gold tot en met {r.uitgewerkt}")
    sleutels_weg = {r.sleutel for r in vervallen}
    for r in vervallen:
        g = sorted(gebruikers.get(r.sleutel, set()) - sleutels_weg)
        vak = "[ ] " if g and r.einde > BEGIN else ""
        u.append(f"- {vak}**{r.sleutel}**, sinds {r.einde}" + ("; nog gebruikt door " + ", ".join(g) if g else ""))
    u += ["", "## Komt eraan", "", "Al bekendgemaakt, nog niet in werking.", ""]
    for d, s, r in straks:
        weg = f"; vervalt op {r.einde}" if r.einde and r.einde > VANDAAG else ""
        u.append(f"- {s}: {', '.join(sorted(set(r.toekomst))) or d}{weg}")
    if not straks:
        u.append("Niets gevonden.")
    u += ["", "Het Basiswettenbestand toont een nieuwe versie van een wet meestal pas rond de dag van ingang."]
    eigen = [w for w in wetten if not w[3]]
    u += ["", "## Nieuwe wetten", "", f"In werking na {BEGIN} en nog niet in dit project. {len(wetten) - len(eigen)} wetten die andere "
          "wetten wijzigen, zijn weggelaten: de gewijzigde wetten staan hierboven.", ""]
    u += [f"- [ ] {d}: [{t}](https://wetten.overheid.nl/{i})" for d, t, i, _ in eigen]
    for kop, apv in (("rond de APV", True), ("overige", False)):
        u += ["", f"## Nieuwe regelingen van Nissewaard: {kop}", ""]
        if apv:
            u += [f"Of er bij een APV-artikel een uitvoeringsbesluit is, is voor het laatst onderzocht voor {onderzoek} "
                  "(`onderzoeksdatum` in `Basis/Looptijd.lean`).", ""]
        u += [f"- [ ] {d}: [{t}](https://lokaleregelgeving.overheid.nl/{i})" for d, t, i, x in lokaal if x == apv]
    if any(r.fout for r in rs):
        u += ["", "## Niet vergeleken", ""] + [f"- {r.sleutel}: {r.fout}" for r in rs if r.fout]
    return "\n".join(u) + "\n"


def lees_gebruikers():
    """Per regeling wie haar importeert of met `vereist` noemt."""
    uit = {}
    hoofd = {p.parent: p.parent.name for d in ("Wetgeving", "Rechtspraak", "Bronnen", "Bekendmakingen") for n in ("Regeling", "Uitspraak", "Bron", "Bekendmaking")
             for p in pathlib.Path(d).rglob(f"{n}.lean")}
    for m, naam in hoofd.items():
        for p in m.rglob("*.lean"):
            t = p.read_text(encoding="utf-8")
            for x in re.findall(r"^import (\S+)", t, re.M) + re.findall(r"^\s*vereist (\w+)", t, re.M):
                for deel in x.split("."):
                    if deel != naam:
                        uit.setdefault(deel, set()).add(naam)
    return uit


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--bijwerk", action="store_true")
    a = p.parse_args()
    rs = [Regeling(f) for f in sorted(pathlib.Path("Wetgeving").rglob("Regeling.lean"))]
    koppel_fouten(rs)
    looptijd = pathlib.Path("Basis/Looptijd.lean").read_text(encoding="utf-8")
    peildatum, onderzoek = ("{:04}-{:02}-{:02}".format(*map(int, re.search(
        rf"def {n} : Datum := ⟨(\d+), (\d+), (\d+)⟩", looptijd).groups())) for n in ("peildatum", "onderzoeksdatum"))
    bekend = {i for r in rs for i in r.ids}
    # Twee groepen: `ex` verdeelt het werk, `paginas` haalt binnen één taak de vervolgpagina's op.
    with concurrent.futures.ThreadPoolExecutor(12) as ex, concurrent.futures.ThreadPoolExecutor(8) as paginas:
        wetten, lokaal = ex.submit(nieuwe_wetten, paginas, bekend), ex.submit(nieuw_lokaal, paginas, bekend)
        eu = ex.submit(bekijk_eu, [r for r in rs if r.id.startswith("CELEX")])
        list(ex.map(bekijk, rs))
        eu.result()
        wetten, lokaal = wetten.result(), lokaal.result()
    if a.bijwerk:
        with concurrent.futures.ThreadPoolExecutor(8) as ex:
            for m in filter(None, ex.map(werk_bij, [r for r in rs if not r.fout])):
                print(m)
    pathlib.Path("ACTUEEL.md").write_text(verslag(rs, wetten, lokaal, lees_gebruikers(), peildatum, onderzoek), encoding="utf-8", newline="\n")
    print("Geschreven: ACTUEEL.md")
    for r in rs:
        if r.fout:
            print(f"{r.sleutel}: {r.fout}", file=sys.stderr)


if __name__ == "__main__":
    main()
