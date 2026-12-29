# Arbeidsomstandighedenwet

BWBR0010346, toestand van 2026-07-01, [brontekst](https://wetten.overheid.nl/BWBR0010346/2026-07-01). Op 26 december 2026 is dat de geldende tekst.

Elk geldend artikel met een inhoudelijke norm heeft een regel. Zonder regel zijn alleen art. 46 (citeertitel) en art. 29b (openbaarmaking van boetes en onderzoeken): dat laatste staat in de tekst, maar geldt nog niet en heeft
nog geen ingangsdatum. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H01/Begrippen.lean`](H01/Begrippen.lean) | 1, 2 | vrijwilliger, arbeidsongeval, waar de wet geldt |
| [`H02/Beleid.lean`](H02/Beleid.lean) | 3–5, 8, 10, 11 | arbobeleid, RI&E, voorlichting, plichten van de werknemer |
| [`H02/ZwareOngevallen.lean`](H02/ZwareOngevallen.lean) | 6, 7 | gevaarlijke stoffen en wat het publiek mag weten |
| [`H02/Ongevallen.lean`](H02/Ongevallen.lean) | 9 | ongevallen melden en bijhouden |
| [`H03/Bedrijfshulpverlening.lean`](H03/Bedrijfshulpverlening.lean) | 1, 15 | werkgever, werknemer en bedrijfshulpverlening; ook voor APV Nissewaard 3:15 |
| [`H03/Raadpleging2026.lean`](H03/Raadpleging2026.lean) | 12 lid 1–2, 33 lid 1 | met wie de werkgever overlegt, ook zoals het tot 1 juli 2026 was |
| [`H03/Beschikking.lean`](H03/Beschikking.lean) | 12 lid 3–5 | de toezichthouder op bezoek, beschikkingen en werknemers |
| [`H03/Bijstand.lean`](H03/Bijstand.lean) | 13–14a, 15a | preventiemedewerker, bedrijfsarts, arbodienst |
| [`H04/NadereRegels.lean`](H04/NadereRegels.lean) | 16–19 | nadere regels, maatwerk, keuring, samenwerking |
| [`H04/Certificatie.lean`](H04/Certificatie.lean) | 20–23, 25 | certificaten en instellingen |
| [`H05/Toezicht.lean`](H05/Toezicht.lean) | 24, 26, 29a | de toezichthouder |
| [`H05/Bevelen.lean`](H05/Bevelen.lean) | 27–29 | eis, stillegging, bestuursdwang, werkonderbreking |
| [`H06/Vrijstelling.lean`](H06/Vrijstelling.lean) | 30, 31 | vrijstelling, ontheffing en beroep |
| [`H07/Overtredingen.lean`](H07/Overtredingen.lean) | 32–34, 44 | wat strafbaar of beboetbaar is, en de hoogte van de boete |
| [`H07/Boeteprocedure.lean`](H07/Boeteprocedure.lean) | 34 lid 1–2 en 10–11, 36–38, 43, 45 | de weg naar de boete |
| [`Samenhang/Raadpleging.lean`](Samenhang/Raadpleging.lean) | 1, 12 | de organen van de Wet op de ondernemingsraden |
| [`Samenhang/Eis.lean`](Samenhang/Eis.lean) | 27 | een eis en het instemmingsrecht |
| [`Samenhang/Handhaving.lean`](Samenhang/Handhaving.lean) | 32, 33 lid 3 | boete of strafrecht |
| [`Samenhang/Grondwet.lean`](Samenhang/Grondwet.lean) | 12, 16 | art. 19 lid 2 Grondwet |
| [`Samenhang/BurgerlijkWetboek.lean`](Samenhang/BurgerlijkWetboek.lean) | 4, 14 lid 7 | de zieke werknemer en het medisch geheim in Boek 7 BW |

## Koppelingen

- [Wet op de ondernemingsraden](../WetOpDeOndernemingsraden/README.md): wie een ondernemingsraad of personeelsvertegenwoordiging heeft, en art. 21 en 27 voor de preventiemedewerker.
- [Awb](../AlgemeneWetBestuursrecht/README.md): toezicht, bekendmaking, bezwaar en beroep, mandaat en de bestuurlijke boete.
- [Wet op de economische delicten](../WetEconomischeDelicten/README.md) en [Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md): wat strafbaar is, en de bedragen van de boetecategorieën.
- [Wet open overheid](../WetOpenOverheid/README.md) (art. 7), [Algemene wet op het binnentreden](../AlgemeneWetOpHetBinnentreden/README.md) (art. 24 lid 3) en [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md) (art. 43).
- De [Grondwet](../Grondwet/README.md) vraagt in art. 19 lid 2 om regels over bescherming bij de arbeid.
- Nog niet uitgewerkte bepalingen staan als `vereist` bij de regel; `lake exe wetgeving nodig Arbeidsomstandighedenwet` toont ze. Het meeste daarvan is het Arbeidsomstandighedenbesluit.

## Gekozen lezingen

- **Maximum na verhoging (art. 34 lid 5 en 7).** "Onverminderd het derde en vierde lid" betekent hier dat ook de verhoogde boete onder het maximum blijft.
- **Waarschuwing (art. 28a).** Zij moet nog gelden op de dag waarop de latere overtreding is geconstateerd, niet op de dag van het bevel.
- **Plichten van de werknemer (art. 11).** Wie niets is uitgelegd, kan verkeerd gebruik van middelen niet worden verweten; gevaar melden moet altijd.
- **Volgorde van maatregelen (art. 3 lid 1 onder b).** De werkgever neemt de eerste maatregel in de volgorde die kan worden gevergd. In werkelijkheid zijn vaak meer maatregelen naast elkaar nodig.
- **Werkonderbreking (art. 29).** Wie vergeet te melden (lid 3), verliest zijn loon niet.

## Wat ontbreekt

- Wat het Arbeidsomstandighedenbesluit regelt: welke bedrijven onder art. 6 vallen, welke overtredingen ernstig of soortgelijk zijn, voor wie voorschriften gelden. Dat is invoer.
- De boetebedragen per overtreding (art. 34 lid 10) staan in een beleidsregel en zijn invoer.
- Art. 7 lid 3 (geen tijdelijk uitstel van openbaarmaking) heeft geen eigen regel: art. 5.1 lid 4 Wet open overheid staat nog niet in Lean.
- De eisen voor agressiebeheersing in APV 3:15 lid 2 j staan niet in deze wet als concrete norm en blijven daar invoer.
