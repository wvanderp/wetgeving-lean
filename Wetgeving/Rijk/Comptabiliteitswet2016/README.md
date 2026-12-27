# Comptabiliteitswet 2016

BWBR0039429, toestand van 4 juni 2026, [brontekst](https://wetten.overheid.nl/BWBR0039429/2026-06-04). Op 27 december 2026 is dat de geldende tekst.

Deze wet regelt hoe het Rijk begroot, uitgeeft en verantwoordt, en wat de Algemene Rekenkamer mag. Elk artikel met een norm heeft een regel, en elke regel doet mee in een andere regel of een stelling. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H01/Begrippen.lean`](H01/Begrippen.lean) | 1.1 | colleges, rechtspersonen met een wettelijke taak, stelsels, slotverschil |
| [`H02/Samenstelling.lean`](H02/Samenstelling.lean) | 2.1–2.3, 2.5, 2.7–2.10, 2.12, 4.3, 4.4 | welke begrotingen er zijn, wie ze beheert, wat erin staat |
| [`H02/Begrotingsfonds.lean`](H02/Begrotingsfonds.lean) | 2.11 | begrotingsfondsen, zoals het deltafonds van de [Waterwet](../Waterwet/README.md) |
| [`H02/Stelsel.lean`](H02/Stelsel.lean) | 2.4, 2.13–2.19 | in welk jaar geld telt, en wanneer het buiten de begroting blijft |
| [`H02/Agentschappen.lean`](H02/Agentschappen.lean) | 2.6, 2.20, 2.21, 2.33 | agentschappen en reserves |
| [`H02/Kalender.lean`](H02/Kalender.lean) | 2.22–2.28, 2.37–2.39, 7.15, 7.33 | van Prinsjesdag tot Verantwoordingsdag; werken zonder begrotingswet |
| [`H02/Verantwoording.lean`](H02/Verantwoording.lean) | 2.29–2.36, 2.40, 3.8, 4.17 | jaarverslag, rijksrekening, slotwet en decharge |
| [`H03/Normen.lean`](H03/Normen.lean) | 3.1–3.9, 7.12, 7.13 | normen, en welke de Rekenkamer toetst |
| [`H04/Verantwoordelijkheden.lean`](H04/Verantwoordelijkheden.lean) | 4.1, 4.2, 4.5, 4.17–4.19 | wie waarover gaat; de raming van de Staten-Generaal |
| [`H04/Rechtshandelingen.lean`](H04/Rechtshandelingen.lean) | 4.6–4.9 | wie de Staat bindt, deelnemingen, geldigheid |
| [`H04/Voorhang.lean`](H04/Voorhang.lean) | 2.20, 4.7, 4.10 | de dertig dagen wachten na een melding aan de Kamer |
| [`H04/Subsidieregelingen.lean`](H04/Subsidieregelingen.lean) | 4.10 | einddatum van subsidieregelingen |
| [`H04/Financien.lean`](H04/Financien.lean) | 3.10, 4.11–4.16, 4.20, 5.9, 6.6, 6.8, 7.40 | toezicht en regels van de minister van Financiën |
| [`H05/Schatkistbankieren.lean`](H05/Schatkistbankieren.lean) | 5.1–5.8, 6.7 | publiek geld buiten het Rijk |
| [`H06/Toezicht.lean`](H06/Toezicht.lean) | 6.1–6.5, 6.9 | toezicht van ministers op ontvangers van geld |
| [`H07/Rekenkamer.lean`](H07/Rekenkamer.lean) | 7.1–7.11 | leden, ontslag en besluiten van de Rekenkamer |
| [`H07/Onderzoek.lean`](H07/Onderzoek.lean) | 7.14–7.23, 7.30–7.32, 7.37–7.39, 2.37 lid 3 | bezwaar, indemniteit en rapporten |
| [`H07/BuitenHetRijk.lean`](H07/BuitenHetRijk.lean) | 7.24–7.29, 7.34–7.36 | onderzoek bij bedrijven en instellingen |
| [`H07/Openbaarheid.lean`](H07/Openbaarheid.lean) | 7.41, 7.42 | wat bij de Rekenkamer op te vragen is |
| [`H08/Noodwetgeving.lean`](H08/Noodwetgeving.lean) | 8.1 | afwijken in buitengewone omstandigheden |
| [`H10/Overgangsrecht.lean`](H10/Overgangsrecht.lean) | 10.1–10.3, 10.5–10.7 | welke wet voor welk begrotingsjaar geldt |
| [`Samenhang/`](Samenhang) | | [Grondwet](Samenhang/Grondwet.lean), [gemeentelijke rekenkamers](Samenhang/Rekenkamers.lean) |
| [`Scenarios/`](Scenarios) | | [de Staat redt een bank](Scenarios/StaatRedtEenBank.lean), [een subsidie zonder grondslag](Scenarios/SubsidieZonderGrondslag.lean) |

Zonder regel: hoofdstuk 9 en art. 10.4 (wijziging van andere wetten en van deze wet) en art. 10.8 (citeertitel).

## Koppelingen

- [Grondwet](../Grondwet/README.md) art. 40, 51, 65, 67, 77, 78 en 105; [Awb](../AlgemeneWetBestuursrecht/README.md) art. 1:3, 4:21, 5:13 en 5:15; [Wet open overheid](../WetOpenOverheid/README.md) art. 2.2, 5.1, 5.2 en de bijlage; [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md) (feestdagen);
  [Gemeentewet](../Gemeentewet/README.md) (rekenkamer).
- De wetten die hiernaar verwijzen, hebben zelf een bestand `Samenhang/Comptabiliteitswet.lean`: de [Kieswet](../Kieswet/README.md), de [Wet op de inlichtingen- en veiligheidsdiensten 2017](../WetInlichtingenEnVeiligheidsdiensten2017/README.md) en de [Wet op de rechterlijke organisatie](../WetOpDeRechterlijkeOrganisatie/README.md).

## Gekozen lezingen

- **Vragen binnen dertig dagen (art. 2.20, 4.7 en 4.10).** De dertigste dag na de melding telt nog mee. Een vijfde van de Tweede Kamer is dertig leden, van de Eerste Kamer vijftien.
- **Negatieve ramingen (art. 2.7 lid 3).** Omdat de wet ze bij "Nog onverdeeld" apart toestaat, kunnen ze bij een ander artikel niet.
- **Nieuw beleid onder de uitzondering (art. 2.25 en 2.27)** mag zonder terughoudendheid worden uitgevoerd.
- **Minder verantwoorden (art. 4.2 lid 3)** kan alleen bij een ontvanger die geld uit meer dan één begroting krijgt.
- **Art. 7.36** past art. 7.34 lid 1 tot en met 9 toe; de uitsluiting van lid 10 geldt bij Europees geld dus niet.
- **Een vergeten verplichting (art. 2.14 lid 4)** gaat voor op de keuze voor het jaar van betaling (lid 3).

## Wat ontbreekt

- De Wet rechtspositie rechterlijke ambtenaren (ontslag van leden) en de Coördinatiewet uitzonderingstoestanden (noodtoestand) zijn gelezen, maar staan nog niet in Lean. Ook het begrip financiële onderneming (art. 1:1 Wft) is invoer.
- De regels van de minister van Financiën op grond van art. 4.20, zoals de Rijksbegrotingsvoorschriften, de Regeling agentschappen en de drempelbedragen van art. 4.7 lid 3 onder e en 5.2 lid 2 onder d, zijn niet opgezocht.
- Het reces van de Tweede Kamer is invoer.
- Art. 2.13 lid 2 onder c vraagt de openstaande betaling per verplichting; het model rekent met het totaal van een artikel.
