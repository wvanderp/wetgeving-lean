# Telecommunicatiewet

[Brondocument](https://wetten.overheid.nl/BWBR0009950/2024-02-09)

Bron: BWB-toestand `2024-01-01_0` (geldend van 1 januari 2024 tot 28 juni 2025), uit de BWB-repository.

- [x] `H05/Kabels.lean`: de begrippen van art. 1.1 (openbaar elektronisch communicatienetwerk, kabels, openbare gronden), art. 5.1, 5.2 lid 1, 5.4 lid 1–2, 5.6, 5.15 en 5.16. "Openbare weg" is niet gedefinieerd; we volgen de [Wegenwet](../Wegenwet/README.md) (`openbareWeg`).
- [ ] Art. 5.2 lid 2–11, 5.3, 5.5, 5.7–5.14 (niet-openbare gronden, schadevergoeding, verplaatsing) zijn niet uitgewerkt: zij beantwoorden de vraag "voorziet de wet" voor openbare plaatsen en openbaar water niet.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0009950/2024-02-09)

- [x] APV 2:11 lid 3 → hoofdstuk 5, in het bijzonder art. 5.2 en 5.4 (gedoogplicht en instemmingsbesluit voor kabelwerkzaamheden). **Koppelpunt:** `art5_4_voorziet` op een `Kabelwerk` vervangt het deel "Telecommunicatiewet" van `andereRegeling` in `Apv.H2.art2_11_verboden`. Bewezen: de wet voorziet ook als de instemming ontbreekt (`voorziet_zonderInstemming`) en nooit voor nutsleidingen (`voorziet_geenNutsleiding`), zoals de toelichting zegt.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:24 lid 4 → hoofdstuk 5 (kabels) in openbare wateren (`Grond.water`). **Koppelpunt:** `art5_4_voorziet` levert de waarde `.telecommunicatiewet` in `Apv.H5.Waterregeling`. De uitvoeringsregels staan in de [Telecommunicatieverordening Nissewaard](../TelecommunicatieverordeningNissewaard/README.md).
- [ ] Interpretatiekeuze: "voor eenieder toegankelijk" (art. 1.1, openbare gronden onder b) betrokken op alles onder b, ook op het water zelf.
