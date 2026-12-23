# Hof Arnhem-Leeuwarden 18 maart 2025, aanmaningskosten Renkum

[ECLI:NL:GHARL:2025:1594](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:GHARL:2025:1594), hoger beroep tegen
[ECLI:NL:RBGEL:2023:2695](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBGEL:2023:2695)

Een belastingplichtige maakt bezwaar tegen € 8 aanmaningskosten. De gemeente beslist te laat en schrapt de kosten pas
als er al beroep loopt. De rechtbank verklaart het beroep niet-ontvankelijk, omdat er niets meer te winnen is, en kent
€ 418,50 aan proceskosten toe. Het hof bevestigt dat.

## Uitkomst

**De motivering draagt de bevestiging** (`bevestiging_gedragen`). Zij rust op deze stappen; valt er een weg, dan volgt
de beslissing niet meer vanzelf:

| Stap | Rov. | Bewijs |
|---|---|---|
| Door de € 8 te schrappen is "geheel aan het beroep" tegemoetgekomen (art. 6:20 lid 3 Awb) | 2.10 | `lezing_nodig` |
| Het aparte beroep van 25 november 2022 was te laat | 2.8 | `termijn_nodig` |
| De zitting was voor dit beroep niet nodig, en de zaak is licht | 2.12 | `kosten_iff` |

De eerste twee stappen zijn te missen als je overneemt wat de rechtbank in haar rov. 18 vond: ook bij de uitspraak op
bezwaar zelf bestond geen belang meer (`metOordeelRechtbank_gedragen`). Het hof herhaalt dat niet.

De Hoge Raad verklaarde het cassatieberoep op 18 december 2026 niet-ontvankelijk met art. 80a Wet RO, omdat het
"duidelijk niet kan slagen" ([ECLI:NL:HR:2026:2170](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:HR:2026:2170)).
De uitspraak van het hof blijft dus in stand. De Hoge Raad motiveert dat niet verder.

## Bestanden

- `Kader.lean`: van oordelen naar de uitspraak die de rechtbank behoorde te doen (art. 6:20, 8:75 en 8:113 Awb), met de
  uitleg uit [HR 2019](../../HogeRaad/HorenNevenverzoekenHR2019/README.md) en
  [HR 2012](../../HogeRaad/ProceskostenNietTijdigHR2012/README.md).
- `Beslissing.lean`: wat het hof vaststelt, de toets, het horen, de proceskosten en het griffierecht.
- `Procedure.lean`: de aanmaningskosten, alle termijnen en de dwangsom, nagerekend. De gemeente had uiterlijk op
  22 augustus 2022 moeten beslissen (`nietTijdig_beslist`).

Opvallende punten staan in [BEVINDINGEN.md](BEVINDINGEN.md).

## Interpretatiekeuzes

- `Lezing` in `Kader.lean`: telt een verzoek om kostenvergoeding mee bij "geheel aan het beroep tegemoet"? Het hof zegt
  van niet; het kader houdt beide lezingen open.
- Het hof bevestigt als de rechtbank besliste wat zij behoorde te beslissen. Dat zij haar beslissing anders motiveerde,
  is geen reden om te vernietigen (art. 8:113 lid 1 Awb).

## Recht op de datum van de uitspraak

De gebruikte artikelen zijn in het Basiswettenbestand vergeleken op de data van de zaak (28 mei 2022 tot 18 maart 2025)
en op de peildatum 9 februari 2024. Zij luidden steeds hetzelfde, behalve de bedragen: de aanmaningskosten (€ 8 in 2022,
€ 9 in 2024) en de puntwaarden voor proceskosten. Daarvoor zijn de bedragen van het juiste jaar gebruikt.

## Niet uitgewerkt

- De bevoegdheid van de invorderingsambtenaar, de wettelijke rente en de redelijke termijn. Daarover oordeelde alleen de
  rechtbank.
- Het gewicht "licht" is invoer. Het hof verwijst naar het richtsnoer van de gerechtshoven
  ([ECLI:NL:GHARL:2024:5335](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:GHARL:2024:5335), onderdeel 1.3 onder
  f): een beroep dat alleen over niet tijdig beslissen gaat, is licht. Dat richtsnoer noemt zichzelf niet bindend.
- De uitnodiging van de invorderingsambtenaar voor de zitting (rov. 1.9) en de weigering van proceskosten in hoger beroep
  (onderdeel 3).
