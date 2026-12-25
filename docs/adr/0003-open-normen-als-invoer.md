# 0003. Een oordeel van een mens is invoer, geen berekening

- **Status:** geldt
- **Datum:** 17 december 2026
- **Wie:** agent; op 23 december 2026 aan de beheerder gemeld als keuze die anders kan

## Context

Veel regels bevatten een open norm, zoals "in het belang van de openbare orde". De wet laat dat oordeel aan een bestuursorgaan of
een rechter. Een computer kan het niet uit de tekst afleiden.

## Besluit

Feiten en oordelen over open normen zijn invoer. Lean legt vast wat er volgt als het oordeel er ligt.

Kun je een tekst op twee manieren lezen, dan kiest het model één lezing. Die keuze staat op één plek, met de andere lezing erbij.

## Gevolgen

- Het model zegt niet of een besluit redelijk is. Het zegt wel welke oordelen nodig zijn en wat eruit volgt.
- Een uitkomst is zo goed als de invoer.
- Het risico is dat ook iets wat de wet wél regelt als ja/nee-invoer binnenkomt. Een review op 24 december 2026 vond dat 59% van de
  invoervelden ja/nee is, en dat een deel daarvan een regel verbergt die te berekenen is. Zie
  [0005](0005-geen-nagebootste-afhankelijkheden.md) voor de grens.

De afspraken zelf staan in [CONTRIBUTING.md](../../CONTRIBUTING.md#afspraken-voor-de-code).
