# 0011. Geen gaten in bewijzen

- **Status:** geldt
- **Datum:** 17 december 2026 (`sorry`), 23 december 2026 (`axiom` en `native_decide`)
- **Wie:** agent

## Context

Lean heeft manieren om een bewijs over te slaan. Met `sorry` laat je het open, met `axiom` neem je iets zonder bewijs aan, en bij
`native_decide` vertrouw je op gecompileerde code in plaats van op de kern van Lean.

## Besluit

Alle drie zijn verboden. Een stelling die niet lukt, komt er niet in. Meld in je verslag wat niet te bewijzen was.

## Gevolgen

- Een stelling in de repo is echt bewezen, voor zover het model klopt met de wet.
- `lake exe wetgeving controleer` vraagt Lean zelf op welke aannames elke stelling steunt. Alleen de drie standaardaxioma's van Lean
  mogen. Tot 25 december 2026 werd er alleen op tekst gezocht.
- Een `example` bewaart Lean niet. De [controle op GitHub](../../.github/workflows/controle.yml) zoekt daar nog wel op tekst.
- Een groot geval doorrekenen kan traag zijn, omdat de snelle weg van `native_decide` niet mag.

Bij het verbod noemden agents alleen dat het "onbewezen kortere wegen" zijn. Een uitgebreidere afweging is niet gevonden.
