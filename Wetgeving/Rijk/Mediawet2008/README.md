# Mediawet 2008

BWBR0025028, toestand van 31 oktober 2026, [brontekst](https://wetten.overheid.nl/BWBR0025028/2026-10-31). Op 28 december 2026 is dat de geldende tekst.

Uitgewerkt is een klein deel: hoe een nieuwe omroep een voorlopige erkenning krijgt en verliest, en wat het Commissariaat voor de Media kan doen. Dat is gekozen voor het
[scenario over een omroep die uit het bestel moet](Scenarios/OmroepUitHetBestel.lean). Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H02/Erkenning.lean`](H02/Erkenning.lean) | 2.23, 2.24, 2.26, 2.29, 2.32, 2.142a, 2.178, 9.14d, 9.14d1 | eisen aan een nieuwe omroep, en hoe lang een erkenning geldt |
| [`H02/Intrekking.lean`](H02/Intrekking.lean) | 2.33, 2.138, 2.154, 7.16a | de vijf gronden om een erkenning in te trekken |
| [`H02/Afwikkeling.lean`](H02/Afwikkeling.lean) | 2.138a, 2.166 | eindafrekening, programmamateriaal en de algemene mediareserve |
| [`H07/Sancties.lean`](H07/Sancties.lean) | 7.11, 7.12, 7.14, 7.20, 2.177 | boete, last onder dwangsom en andere maatregelen van het Commissariaat |
| [`Samenhang/AlgemeneWetBestuursrecht.lean`](Samenhang/AlgemeneWetBestuursrecht.lean) | | de intrekking als besluit: horen, afwegen, bezwaar en schorsing |
| [`Samenhang/Grondwet.lean`](Samenhang/Grondwet.lean) | | geen voorafgaand toezicht op de inhoud |
| [`Scenarios/`](Scenarios) | | [een omroep moet uit het bestel](Scenarios/OmroepUitHetBestel.lean) |

## Koppelingen

- [Awb](../AlgemeneWetBestuursrecht/README.md): wat een bestuurlijke sanctie is (art. 5:2), de last wegens niet meewerken (5:20 en 5:32), horen (4:8 en 4:9), belangenafweging (3:4), inwerkingtreding
  (3:40), bezwaar (6:7 en 6:16) en voorlopige voorziening (8:81 en 8:85).
- [Grondwet](../Grondwet/README.md) art. 7 lid 2 en [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md).

## Gekozen lezingen

- **"Een bestuurlijke sanctie als bedoeld in titel 7.2" (art. 2.33 lid 2).** Beide lezingen staan in `Lezing`, omdat hierover een procedure loopt; het model kiest niet. In de ene gaat het om de soort sanctie, in de andere om de
  grondslag. Zij verschillen alleen bij een last onder dwangsom wegens art. 5:20 Awb (`lezingen_verschil`).
- **Twee sancties.** Eén besluit telt als één sanctie. In `Dossier.lid2PerOvertreding` telt elke overtreding in een boetebesluit apart.
- **"Binnen een jaar"** gaat over de tijd tussen de twee sancties. De dag precies een jaar later telt nog mee.
- **De aanwijzing (art. 7.16a)** is een enkele last in de zin van art. 5:2 lid 2 Awb, en dus geen bestuurlijke sanctie.
- **Afwikkeling na intrekking (art. 2.138a lid 5).** Het "en" tussen de onderdelen is gelezen als "of". De termijnen lopen vanaf de laatste dag van de erkenning.
- **Belangenafweging.** Bij art. 2.33 lid 1 is er niets af te wegen, want de minister moet intrekken. Zo ziet de minister het ook. Of het evenredigheidsbeginsel of art. 10 EVRM daar toch ruimte laat, is een vraag voor de rechter.

## Wat ontbreekt

- De gewone erkenning en de samenwerkingsomroep (art. 2.24a en 2.25). Art. 2.33 lid 1 is dus alleen voor een voorlopige erkenning uitgewerkt.
- De concessie, het geld, de programmering, reclame, commerciële omroepen, en de regionale en lokale omroep.
- Het Mediabesluit 2008 en de beleidsregels van het Commissariaat zijn niet opgezocht. Of de minimumcontributie van € 8,50 is aangepast (art. 2.24 lid 2), is niet nagegaan.
- Art. 7.12 is op 31 oktober 2026 gewijzigd. Voor de normen in het scenario maakt dat niets uit; dat is vergeleken met de versie van 11 september 2025.
