# 0016. Een uitspraak wordt getoetst aan het recht van haar eigen datum

- **Status:** geldt; de regel over later recht is door [0023](0023-het-recht-dat-nu-geldt.md) omgedraaid: nu krijgt juist het oude
  recht een eigen bestand
- **Datum:** 23 en 24 december 2026
- **Wie:** agent

## Context

Een rechter past het recht toe dat voor die zaak geldt. Dat is vaak een andere versie dan die in de repo. Bij asielzaken uit 2026
was de regeling voor te laat beslissen na februari 2024 veranderd.

## Besluit

- Toets een uitspraak aan de versie die voor haar gold. Kijk daarbij ook naar het overgangsrecht.
- Verander de regels van de peildatum niet voor een uitspraak. Later recht krijgt een eigen bestand bij de regeling, met het jaar in de
  naam en de versie als invoer. Het voorbeeld is
  [NietTijdig.lean](../../Wetgeving/Rijk/Vreemdelingenwet2000/H07/NietTijdig.lean), dat tot december 2026 `NietTijdig2026.lean` heette.

## Gevolgen

- Oude en nieuwe regels staan naast elkaar en zijn te vergelijken.
- De README van elke uitspraak zegt of de artikelen toen hetzelfde luidden.
- Volgt de repo straks het recht van nu, dan draait het probleem om: juist het oude recht moet dan bewaard blijven voor
  oudere uitspraken. Dat is geregeld in [0023](0023-het-recht-dat-nu-geldt.md).
