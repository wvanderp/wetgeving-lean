# 0015. Een uitspraak toetst het recht en maakt het niet

- **Status:** geldt
- **Datum:** 23 december 2026
- **Wie:** uitgangspunt van de beheerder, uitwerking van een agent

## Context

De beheerder wilde rechtszaken toevoegen om te zien of de juridische basis van een uitspraak klopt. Het uitgangspunt was: in Nederland
is een rechtszaak er niet om recht te maken, maar om het toe te passen.

## Besluit

Uitspraken staan in `Rechtspraak/`, los van `Wetgeving/`. Een uitspraak rekent met de wet. Een regeling steunt nooit op een uitspraak.

Lean kijkt of de beslissing volgt uit de wet en uit wat de rechter heeft vastgesteld. Zegt de rechter ergens niets over, dan
vult het model dat niet in. De uitkomst is dat de motivering de beslissing draagt, onvolledig is of haar niet draagt.

## Gevolgen

- Een verschil tussen wet en uitspraak blijft zichtbaar. Het model past de wet niet aan de uitspraak aan.
- Lean oordeelt niet of een redelijkheidsoordeel juist is, en ook niet of de feiten kloppen.
- De grens is niet altijd scherp. Art. 6:162 BW verwijst zelf naar ongeschreven recht, dat je alleen in rechtspraak vindt. Zo'n uitleg
  staat bij de uitspraak die haar geeft, niet bij de wet.
- `lake exe wetgeving controleer` bewaakt de richting. Namen van partijen komen niet in de repo.

De werkwijze staat in [Rechtspraak/README.md](../../Rechtspraak/README.md).
