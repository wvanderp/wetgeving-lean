# Rb. Den Haag, zittingsplaats Haarlem, 24 december 2026: geen dwangsom in asielzaken

[ECLI:NL:RBDHA:2026:38403](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBDHA:2026:38403), NL26.66081 en
NL26.66601, meervoudige kamer. Hoger beroep staat open.

Twee asielzoekers wachten te lang op een besluit. Sinds 16 oktober 2026 mag de rechter in vreemdelingenzaken geen dwangsom
meer opleggen (art. 71b Vw 2000). De rechtbank vindt dat dit mag van het Unierecht. De minister krijgt 4 en 12 weken, zonder
dwangsom. [Amsterdam](../DwangsomAsielAmsterdamRb2026/README.md) besliste drie weken eerder het omgekeerde.

## Uitkomst

**De motivering draagt de beslissing** (`geenDwangsom_gedragen`), als je de oordelen van de rechtbank overneemt. Deze stappen
zijn nodig:

| Stap | R.o. | Bewijs |
|---|---|---|
| "Doeltreffend" vraagt alleen toegang tot de rechter en een nieuwe termijn | 6.2 en 6.3 | `lezing_nodig` |
| Geen strijd met doeltreffendheid, gelijkwaardigheid of een ander beginsel | 7.2–7.5 | `beginselen_nodig` |

Niet nodig zijn r.o. 5 (`rov5_nietNodig`) en r.o. 8 over art. 120 Grondwet (`grondwet_nietNogEens`).

**De eerste stap steunt op een ruime lezing van een arrest.** De rechtbank leidt haar regel af uit punt 35 van
[Wojewoda Śląski](../../HofVanJustitieEU/WojewodaSlaskiHvJ2026/README.md). De zin die zij aanhaalt begint met "Indien dit het
geval is", en dat slaat op overmacht. Overmacht stelt de rechtbank niet vast. Naar de letter gelezen zwijgt het punt dus, en
zonder andere grond is de motivering dan onvolledig (`punt35_beslist`). De lezing van de rechtbank kan nog steeds juist zijn,
maar dan op een andere grond.

## Haarlem tegenover Amsterdam

Beide motiveringen dragen hun eigen beslissing (`beide_gedragen`). Zij spreken elkaar op één punt tegen: wat "doeltreffend"
vraagt in art. 47 Handvest (`alleen_lezing_verschilt`, `lezing_beslist`).

| | Haarlem | Amsterdam |
|---|---|---|
| Tijdig beslissen is door het Unierecht gewaarborgd | ja (5.2) | ja (9.1, 9.4) |
| Wat is doeltreffend? | **toegang en een nieuwe termijn** (6.2) | **ook een middel tot naleving** (9.3) |
| Volstaat schadevergoeding achteraf? | open (6.4) | nee (9.4) |
| Torubarov, punt 72 en 73 | alleen na een inhoudelijk oordeel (6.2.1) | bij elke uitspraak (9.3) |
| Andere beginselen | niet geschonden (7) | niet besproken (9.9) |
| Nieuwe termijn | 4 en 12 weken | 2 weken |

Met de lezing van de ander is elke motivering onvolledig, omdat elk openlaat wat de ander wel beoordeelt
(`haarlem_metLezingAmsterdam`, `amsterdam_metLezingHaarlem`). Lean beslist niet welke lezing juist is.

## Bestanden

- `Kader.lean`: van oordelen naar dwangsom, voor beide uitspraken. `dwangsomNu_iff` zegt precies wanneer de dwangsom volgt.
- `Beslissing.lean`: wat de rechtbank vaststelt, welke stappen nodig zijn, en de toets aan de aangehaalde arresten.
- `Zaken.lean`: het overgangsrecht, de termijnen, het dictum en de proceskosten, nagerekend. Alles klopt, op één dag na
  zonder gevolg (`termijn1_eenDagVerschil`).
- `Vergelijking.lean`: Haarlem naast Amsterdam.

Opvallende punten staan in [BEVINDINGEN.md](BEVINDINGEN.md).

## De datum

De tekst laat de datum open ("Uitgesproken in het openbaar en bekendgemaakt op:"). De metadata noemen 24 december 2026 als
uitspraakdatum. 23 december is daarin een publicatiedatum. Wij houden 24 december aan, ook als dag van verzending.

## Recht op de datum van de uitspraak

Beide aanvragen zijn van vóór 12 juni 2026. Daarop blijven de Procedurerichtlijn en de oude beslistermijn van toepassing (`oudeBeslistermijn`).

- Art. 71b en 71c Vw 2000 staan in `Vreemdelingenwet2000/H07/NietTijdig.lean`, met de versies van 15 april 2025 en 16 oktober 2026 en het
  overgangsrecht. De versie is invoer.
- Art. 42 Vw 2000 is op 12 juni 2026 vervallen. De oude tekst staat in `H03/BeslistermijnTot2026.lean`, het overgangsrecht in
  `H03/Overgangsrecht2026.lean`. Lid 1 luidde tot die dag zoals in 2024. Lid 5 is op 28 maart 2025 gewijzigd; ook dat is invoer.
- De gebruikte artikelen van de Awb (6:2, 6:12, 8:55d, 8:72 en 8:75) zijn in het Basiswettenbestand vergeleken met de toestand
  van 17 december 2026 en luiden hetzelfde. Art. 4:17 en 8:41 zijn wel gewijzigd; die gebruiken we hier niet.
- De Grondwet is sinds 22 februari 2023 niet gewijzigd. Voor de proceskosten is de puntwaarde van 2026 toegevoegd.

## Interpretatiekeuzes

- `Lezing` in `Kader.lean`: wat "doeltreffend" vraagt.
- `Lezing35` bij Wojewoda Śląski en `Reikwijdte` bij [Torubarov](../../HofVanJustitieEU/TorubarovHvJ2019/README.md): hoe ver de
  arresten reiken.
- Het doeltreffendheidsbeginsel is een apart oordeel, al leidt de rechtbank het in r.o. 7.2 af uit r.o. 6.

## Niet uitgewerkt

- Of een oordeel over een beginsel juist is, zoals de vergelijking met de naturalisatieprocedure (r.o. 7.3).
- De eerdere arresten over het verlagen van een beschermingsniveau (r.o. 7.1) en de terugkoppeling (r.o. 12).
- Het griffierecht: de uitspraak zegt er niets over.
