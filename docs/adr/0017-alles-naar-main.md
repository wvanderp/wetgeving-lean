# 0017. Al het werk komt op `main`

- **Status:** geldt
- **Datum:** 23 december 2026, opnieuw bevestigd op 24 december 2026
- **Wie:** beheerder

## Context

Eerst werkten meerdere agents tegelijk, elk op een eigen branch. Daarna bleven er branches en werkmappen over. Later stond een
afgerond deel van de Algemene wet bestuursrecht niet op `main`, omdat het op toestemming wachtte.

## Besluit

Werk dat af is, gaat naar `main`. Een aparte branch of werkmap is tijdelijk en wordt daarna opgeruimd. Of `main` naar GitHub gaat,
beslist de beheerder.

## Gevolgen

- Iedereen begint vanaf dezelfde stand.
- Er is geen aparte beoordeling vóór `main`. De bouw en `lake exe wetgeving controleer` moeten dus eerst slagen.
- De lokale `main` kan voorlopen op GitHub.
- Wie tegelijk werkt, gebruikt een eigen werkmap, zet zijn werk op de nieuwste `main` en draait de controles dan opnieuw.

## Over tegelijk werken

De werkwijze wisselde: eerst meerdere agents tegelijk, daarna één wet na de andere. Op 24 december 2026 liet een agent steeds één wet
tegelijk uitwerken, omdat de machine weinig geheugen heeft en agents elkaars werkmap raakten. Op 25 december 2026 liepen er weer
meerdere opdrachten naast elkaar. Een vast besluit hierover is er niet.
