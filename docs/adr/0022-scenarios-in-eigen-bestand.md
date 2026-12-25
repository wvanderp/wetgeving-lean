# 0022. Elk nieuw scenario krijgt een eigen bestand

- **Status:** geldt
- **Datum:** 25 december 2026
- **Wie:** beheerder

## Context

Een scenario volgt een verzonnen geval door de wet. Zulke gevallen stonden als korte voorbeelden tussen de regels, op meer dan
800 plekken. Een langer verhaal was daar moeilijk te vinden.

## Besluit

Een nieuw scenario staat in `Scenarios/` van de regeling waar de vraag over gaat, met één scenario per bestand. De korte voorbeelden bij
een regel blijven staan.

## Gevolgen

- Een scenario is een verhaal dat je zonder de rest kunt lezen.
- Een scenario stelt geen recht vast. `lake exe wetgeving controleer` weigert een regel die op een scenario steunt.

## Afgewezen alternatieven

- **Ook de bestaande voorbeelden verplaatsen.** De beheerder vindt het juist fijn om ze bij de regel te zien.

De vorm van een scenario staat in [CONTRIBUTING.md](../../CONTRIBUTING.md#scenarios).
