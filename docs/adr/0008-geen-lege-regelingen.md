# 0008. Een lege regeling staat er alleen in als iets haar nodig heeft

- **Status:** geldt
- **Datum:** 23 december 2026
- **Wie:** beheerder

## Context

De repo had ongeveer vijftig mappen van regelingen zonder Lean-code. Sommige waren alleen genoemd in een toelichting.

## Besluit

Een regeling zonder Lean-code komt pas in de repo als een andere regel haar nodig heeft. Dat blijkt uit een `vereist`.

## Gevolgen

- Een lege map betekent altijd dat er werk ligt. `lake exe wetgeving volgende` toont het.
- `lake exe wetgeving controleer` weigert een lege map waar niets om vraagt.
- Je kunt aan de mappen niet zien welke wetten er verder nog bestaan.

De beheerder zei het ook strenger: in de repo horen alleen dingen die ergens voor nodig zijn. Sinds
[0006](0006-heel-het-nederlandse-recht.md) worden ook wetten uitgewerkt waar nog niets naar verwijst. De controle geldt daarom alleen
voor lege regelingen.

## Afgewezen alternatieven

- **Eén catalogusbestand met alle regelingen zonder code.** Een agent stelde dit voor; de beheerder koos voor weglaten.
