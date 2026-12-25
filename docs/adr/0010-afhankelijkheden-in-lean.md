# 0010. Afhankelijkheden staan in Lean zelf

- **Status:** geldt
- **Datum:** 23 december 2026
- **Wie:** idee van de beheerder, ontwerp van een agent

## Context

De beheerder wilde in Lean kunnen zeggen dat een regel iets nodig heeft wat nog niet is uitgewerkt, zodat er een kaart van alle
afhankelijkheden ontstaat.

Er was al een Python-hulpmiddel. Dat raadde artikelen uit namen en README's, met de APV als beginpunt. Van de 1.111 koppelingen misten
er 570 een artikel, en minstens één was fout.

## Besluit

- Elke regel krijgt een label met haar artikel: `@[artikel "2:34b" 1]`.
- Wat nog ontbreekt, staat er met `vereist` bij: welke bepaling, voor welke regel en waarom.
- Wat Lean al ziet, omdat de ene regel met de andere rekent, schrijf je niet nog eens op.
- `lake exe wetgeving` leest de kaart uit Lean.

## Gevolgen

- De kaart kan niet ongemerkt achterlopen op de code.
- `vereist` importeert de andere regeling niet. Dat moet zo, want wetten verwijzen in een kring naar elkaar en Lean staat
  geen importkring toe.
- De volgorde van het werk gaat per artikel, niet per wet.
- `controleer` meldt een verwijzing naar een artikel dat niet bestaat.

## Afgewezen alternatieven

- **Afhankelijkheden afleiden uit namen en README's.** Verlaten vanwege de fouten hierboven.
- **De kaart ook als bestand bewaren (`AFHANKELIJKHEDEN.md`).** Dit bestand heeft kort bestaan en is op verzoek van de beheerder
  verwijderd. De beheerder gaf geen reden; de commit (33c5692) zegt dat de andere opdrachten dezelfde informatie geven.

Hoe je `vereist` schrijft, staat in [CONTRIBUTING.md](../../CONTRIBUTING.md#vereist).
