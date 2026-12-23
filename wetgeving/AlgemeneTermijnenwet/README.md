# Algemene termijnenwet

APV 1:2 via art. 145 Gemeentewet.

[Brondocument](https://wetten.overheid.nl/BWBR0002448/2024-02-09)

De [Lean-module](H01/Termijnen.lean) formaliseert art. 1–5a. De citeertitel uit
art. 6 staat in de regelingsgegevens. De historische inwerkingtreding uit art. 7
valt buiten het model op de gekozen peildatum.

De einddagregels zijn relaties over dagnummers. De aanroeper levert de eerste
en nominale laatste dag van de termijn en de kalender. Art. 2 geeft de eis van
twee meetellende dagen afzonderlijk weer. Het gecombineerde einddagmodel geldt
voor vooruitgerekende termijnen. Art. 4 bewaart de eenheid uit het voorschrift
voor de toets aan de wettelijke grens.

- [x] Formaliseer de kalendercorrecties van art. 1–4.
- [x] Echte kalender: [H01/Kalender.lean](H01/Kalender.lean) past art. 1–4 toe op `Wetgeving.Datum`
  (gedeelde kalender in [`wetgeving/Basis/Kalender.lean`](../Basis/Kalender.lean); dag 0 = maandag 1 januari 1).
  `isFeestdag`, `isGelijkgesteld`, `teltMee` (art. 3, met het
  [gelijkstellingsbesluit](../GelijkstellingFeestdagen2022/README.md)), `einddag beginpunt duur` (art. 1, 2 en 4,
  bewezen met `art1_2_einddag_juist`), `verschuif` (als `corrigeerEinddag`), `werkdagenTussen` en `vorigeWerkdag`.
- [ ] Koppelen (fase 2): APV 1:2 is gekoppeld (`Apv.H1.art1_2_uitersteBeslisdatum` gebruikt `verschuif`); APV 4:2–4:3
  ook (`Apv.H4.art4_3_lid2_tijdig` en `art4_3_lid6_omwonendenTijdig` gebruiken `werkdagenTussen`); APV 2:9, 5:13 lid 3 c en 5:24
  lid 2 → `isFeestdag`/`vorigeWerkdag` in plaats van de parameter `Feestdagen` in `ApvNissewaard/H2/Lokaal.lean`.

## Bevindingen

- Art. 1 lid 2 sluit teruggerekende termijnen uit van de verschuiving: "ten minste vier weken vóór", "tien werkdagen
  voor" enz. in APV 1:2, 3:3, 4:2, 4:3, 5:13 en 5:24 worden dus niet verlengd (`art1_lid1_vanToepassing true = false`).
  Art. 2 kent die uitzondering niet met zoveel woorden; het model past art. 2 alleen vooruit toe.
- De wet kent het begrip "werkdag" niet. `werkdagenTussen` telt de dagen die volgens art. 3 meetellen; dat is een
  interpretatiekeuze voor de APV.
- De wet noemt de datum van Koningsdag niet. `koningsdag` (27 april, of 26 april als dat een zondag is) is een aanname
  voor 2014 en later; de bron voor de vieringsdatum is niet geraadpleegd.
- "Voor de toepassing van deze wet" (art. 3 leden 2 en 3): Goede Vrijdag en de aangewezen dagen zijn geen algemeen
  erkende feestdag. Een norm die buiten termijnen "algemeen erkende feestdag" zegt, gebruikt `isFeestdag`.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0002448/2024-02-09)

- [x] APV Toelichting bij 2:3 en APV-termijnen in hoofdstuk 2 → art. 1–3, erkende feestdagen en berekening van termijnen.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:28g en 2:28i → `binnenTermijn` (`H2/Termijnen.lean`), via art. 145 Gemeentewet.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:36 → `art2_36_nageleefd`; 2:37d → `art2_37d_nageleefd`; 2:34b lid 7 → `art2_34b_lid7_tijdig`.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:3 lid 3 en 3:11 lid 2 → art. 1–3 via art. 145 Gemeentewet. De terugrekenende aanvraaggrens valt onder art. 1 lid 2. Gekoppeld in `Apv.H3.art3_3_lid3_uitersteBeslisdatum`.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] Gebruik art. 3 in de APV-kalender voor 4:3 leden 2 en 6, met het [gelijkstellingsbesluit van 8 maart 2022](https://zoek.officielebekendmakingen.nl/stcrt-2022-7812.html).
- [x] Art. 1 lid 2: de einddagregels gelden niet voor de terugrekenende termijnen in APV 4:2 lid 4 en 4:3 leden 1–2 en 6.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Doelbron: [Algemene termijnenwet](https://wetten.overheid.nl/BWBR0002448/2024-02-09).

- [x] 5:13 lid 3 c en 5:24 lid 2 → art. 1–4, via Gemeentewet art. 145; terugrekenende meldingstermijnen worden niet verlengd (art. 1 lid 2). 5:8 lid 3 b → vergelijk art. 3 voor de feestdagkwalificatie, inclusief het afzonderlijke gelijkstellingsbesluit en de vraag of dat buiten termijnberekening doorwerkt.
