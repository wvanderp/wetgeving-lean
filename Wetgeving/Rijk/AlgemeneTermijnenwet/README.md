# Algemene termijnenwet

BWBR0002448, toestand van 2010-10-10, [brontekst](https://wetten.overheid.nl/BWBR0002448/2024-02-09).

## Uitgewerkt

- De [Lean-module](H01/Termijnen.lean) formaliseert art. 1–5a. De citeertitel uit art. 6 staat in de regelingsgegevens. De historische inwerkingtreding uit art. 7 valt buiten het model op de gekozen peildatum.
- De einddagregels zijn relaties over dagnummers. De aanroeper levert de eerste en nominale laatste dag van de termijn en de kalender. Art. 2 geeft de eis van twee meetellende dagen afzonderlijk weer. Het gecombineerde einddagmodel geldt voor vooruitgerekende termijnen. Art. 4 bewaart de eenheid uit het voorschrift voor de toets aan de wettelijke grens.
- Formaliseer de kalendercorrecties van art. 1–4.
- Echte kalender: [H01/Kalender.lean](H01/Kalender.lean) past art. 1–4 toe op `Wetgeving.Datum` (gedeelde kalender in `Basis/Kalender.lean`; dag 0 = maandag 1 januari 1). `isFeestdag`, `isGelijkgesteld`, `teltMee` (art. 3, met de gelijkstellingsbesluiten van [2022](../GelijkstellingFeestdagen2022/README.md) en [2025](../GelijkstellingFeestdagen2025/README.md)), `einddag beginpunt duur` (art. 1, 2 en 4, bewezen met `art1_2_einddag_juist`), `verschuif` (als `corrigeerEinddag`), `werkdagenTussen` en `vorigeWerkdag`.
- Art. 1 lid 2: de einddagregels gelden niet voor de terugrekenende termijnen.
