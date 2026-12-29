# Wet op de inlichtingen- en veiligheidsdiensten 2017

BWBR0039896, toestand van 2026-01-01, [brontekst](https://wetten.overheid.nl/BWBR0039896/2026-12-25).

Wat mogen de AIVD en de MIVD, wie moet dat goedvinden, en wat merkt de betrokkene ervan?

## Uitgewerkt

De hele wet, behalve de artikelen onder "Niet uitgewerkt". De kern is `Inzet.toegestaan`: die rekent uit of een dienst een bevoegdheid op een dag mag gebruiken, met doel, evenredigheid, toestemming en toets.

| Bestand | Artikelen | Onderwerp |
|---|---|---|
| [H01/Begrippen](H01/Begrippen.lean) | 1, 2 | de diensten en hun minister |
| [H02/Taken](H02/Taken.lean) | 3, 5, 6, 8–12 | taken, geïntegreerde aanwijzing, jaarverslag |
| [H02/Organisatie](H02/Organisatie.lean) | 4, 5, 7, 13–16, 104 | coördinator, reisverbod, geen opsporing |
| [H03/Gegevens](H03/Gegevens.lean) | 17–19, 21–25, 60 | eisen aan verwerking, archief, data-analyse |
| [H03/Bevoegdheden](H03/Bevoegdheden.lean) | 32, 36, 38–57, 72, 73 | per bevoegdheid: wie geeft toestemming, hoe lang, wordt zij getoetst |
| [H03/Toestemming](H03/Toestemming.lean) | 26, 28–32, 36, 37 | mag de bevoegdheid worden ingezet? |
| [H03/Inzet](H03/Inzet.lean) | 38–45 | informanten, agenten, doorzoeken, DNA, brieven, hacken |
| [H03/Communicatie](H03/Communicatie.lean) | 46–57 | tappen, bulkinterceptie, plichten van aanbieders |
| [H03/Bewaren](H03/Bewaren.lean) | 20, 27, 39, 41, 43, 47, 48 | hoe lang gegevens blijven |
| [H03/Binnentreden](H03/Binnentreden.lean) | 58, 59, 141, 165 | woningen in, en verslag aan de betrokkene |
| [H03/Verstrekking](H03/Verstrekking.lean) | 61–70, 88, 89 | aan ministers, justitie en buitenlandse diensten |
| [H04/Overige](H04/Overige.lean) | 71–73 | rechtspersonen en maatregelen |
| [H05/Kennisneming](H05/Kennisneming.lean) | 74–85, 157a | inzage en weigering |
| [H06/Samenwerking](H06/Samenwerking.lean) | 86–96 | tussen de diensten, met het buitenland en met de politie |
| [H07/Commissies](H07/Commissies.lean) | 33–35, 97–103, 105, 106, 170 | leden van de toetsingscommissie en de commissie van toezicht |
| [H07/Toezicht](H07/Toezicht.lean) | 107–113, 132–134 | onderzoek en rapporten |
| [H07/Klachten](H07/Klachten.lean) | 114–124 | klachten |
| [H07/Misstanden](H07/Misstanden.lean) | 125–131 | meldingen van binnenuit |
| [H08/Geheimhouding](H08/Geheimhouding.lean) | 135–139 | zwijgen, en stukken voor de rechter |
| [H10/Slot](H10/Slot.lean) | 140–145, 167, 169 | Caribisch Nederland, strafbaarheid, bezwaar en beroep |

Een paar uitkomsten:

- Van alles waarover alleen de minister beslist, blijft één ding ongetoetst: DNA-gegevens voor iets anders gebruiken (`art32_gat`).
- Observeren, doorzoeken en het inzetten van agenten kan zonder dat iemand van buiten vooraf meekijkt, zolang het niet in een woning is (`zonderOnafhankelijkeToets`, `woning_strenger`).
- Een onrechtmatig bevonden toestemming kan niet met spoed worden gerepareerd (`art32_bindend`), en spoed vervangt de rechtbank niet (`spoed_nietBijRechtbank`).
- Wie wordt onderzocht en wie onbekend is, krijgt op een inzageverzoek hetzelfde antwoord (`art82_nietBevestigen`).
- De afdeling toezicht kan niets afdwingen, de klachtafdeling wel (`toezicht_nietBindend`, `art124_bindend`).

## Verhouding tot andere wetten

- [Samenhang/Grondwet](Samenhang/Grondwet.lean): elke toestemming om communicatie te onderscheppen past binnen art. 13 Grondwet, en binnentreden volgens art. 58 en 59 binnen art. 12. Ook de [Algemene wet op het binnentreden](../AlgemeneWetOpHetBinnentreden/README.md) staat hier.
- [Samenhang/Awb](Samenhang/Awb.lean): de commissies zijn geen bestuursorgaan; waar wel en geen beroep openstaat.
- [Samenhang/Strafrecht](Samenhang/Strafrecht.lean): straf en verjaring bij niet meewerken, tappen zonder toestemming, geheimen verklappen.
- [Samenhang/Ontslag](Samenhang/Ontslag.lean): ontslag op staande voet bij het secretariaat (art. 7:677 BW).
- [Samenhang/Nederlanderschap](Samenhang/Nederlanderschap.lean): toezicht op intrekking wegens terrorisme.
- [Samenhang/Comptabiliteitswet](Samenhang/Comptabiliteitswet.lean): een dekmantelbedrijf hoeft niet langs de Kamers en de Rekenkamer, en waarom alleen de toetsingscommissie een eigen regel over contracten heeft.
- Een klacht over een politieman die voor een dienst werkt, gaat niet naar de politie (`politieklacht_perOpdracht`, met de [Politiewet 2012](../Politiewet2012/README.md)).
- De klachtprocedure en de regels voor geheime stukken rekenen met de [Awb](../AlgemeneWetBestuursrecht/README.md), de eisen aan leden van de toetsingscommissie met de [Wet op de rechterlijke organisatie](../WetOpDeRechterlijkeOrganisatie/README.md).

De gekoppelde wetten staan nog in de versie van 9 februari 2024 ([ADR 0023](../../../docs/adr/0023-het-recht-dat-nu-geldt.md)). Een bewijs over twee wetten kan dus versies vergelijken die niet tegelijk golden.

## Interpretatiekeuzes

- **Journalisten en advocaten, art. 30.** De toestemming van de rechtbank komt bovenop de gewone toestemming en de toets. In de andere lezing vervangt zij die.
- **Ondersteunende inzet, art. 28 lid 2.** De toetsingscommissie toetst ook dan. Naar de letter staat art. 30 lid 1 niet op haar lijst (`art30_lid1_lezingen`).
- **Hulp vragen aan het buitenland, art. 90 lid 3.** De toetsingscommissie toetst ook het verzoek, hoewel de paragraaf over haar niet wordt genoemd (`art90_lid3_toetsLetterlijk`).
- **Eén recent gegeven, art. 82.** Is één gegeven niet vrij, dan wordt de hele aanvraag afgewezen. In de andere lezing alleen voor dat gegeven.
- **Zes weken, art. 113 lid 5.** De termijn begint als de minister het rapport ontvangt. De wet noemt geen begin.
- **Zes jaar rechter, art. 33 lid 2.** Jaren in verschillende rechterlijke ambten tellen op, maar niet samen met jaren bij een hoogste bestuursrechter.
- **Toegang voor de tap, art. 58 lid 1 onder f.** Het model volgt de letter; zie [BEVINDINGEN.md](BEVINDINGEN.md).

De memorie van toelichting is voor deze keuzes niet geraadpleegd.

## Niet uitgewerkt

- Art. 146–156a, 157, 159–164 en 168: wijziging en intrekking van andere wetten. Art. 171 en 172: inwerkingtreding en naam. Art. 158 en 166 zijn vervallen.
- Art. 102 en de andere opdrachten voor lagere regels, zoals het besluit over verkeersgegevens (art. 55) en de regeling over naslag (art. 63).
- Art. 137 lid 2 en de verwijzingen naar wetten voor Bonaire, Sint Eustatius en Saba: die wetten staan niet in deze repo.
- De Wet op het hoger onderwijs en wetenschappelijk onderzoek: of een lid de juiste graad heeft (art. 99 lid 3 en 4), is invoer.
- De [Tijdelijke wet onderzoeken AIVD en MIVD naar landen met een offensief cyberprogramma](https://zoek.officielebekendmakingen.nl/stb-2024-88.pdf) (Stb. 2024, 88). Die wijkt voor zulke onderzoeken tijdelijk van deze wet af. Voor die onderzoeken klopt dit model dus niet zonder meer.
- Art. 8 EVRM en de rechtspraak daarover.
- Open normen zoals noodzaak en evenredigheid zijn invoer.

Dit model is niet door een jurist gecontroleerd.
