# 0007. Eén map per regeling, geordend naar wie haar maakt

- **Status:** geldt
- **Datum:** 23 december 2026
- **Wie:** de beheerder vroeg om een andere indeling; een agent ontwierp haar

## Context

De mappen waren ingedeeld rond de APV. Wetten, gemeentelijke besluiten en stukken die geen recht zijn stonden door elkaar, met losse
Lean-bestanden ernaast. Bevindingen over alle wetten stonden bij elkaar.

De beheerder wilde een aparte plek voor dingen die geen wet zijn, geen losse Lean-bestanden, en bevindingen op de plek waar zij horen.

## Besluit

- Elke regeling heeft één map: `Wetgeving/<laag>/<Regeling>/`. De laag is Rijk, Internationaal, Europa, Provincie, Waterschap of
  Gemeente.
- Wat geen wet is maar wel nodig, zoals een collecterooster, staat in `Bronnen/`. Gedeelde begrippen, zoals de kalender, staan
  in `Basis/`.
- Alles over een regeling staat in haar eigen map: gegevens, bronlijst, uitleg en `BEVINDINGEN.md`.
- Een bevinding over twee regelingen staat bij de regeling die verwijst.

## Gevolgen

- De mapnaam is de sleutel van de regeling en moet uniek zijn.
- `lake exe wetgeving controleer` weigert losse bestanden en dubbele namen.
- Er is geen lijst van alle bevindingen bij elkaar. Zoek daarvoor op bestandsnaam.
