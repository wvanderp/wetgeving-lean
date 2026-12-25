# 0005. Geen nagebootste afhankelijkheden

- **Status:** geldt
- **Datum:** 23 december 2026
- **Wie:** de beheerder stelde de eis; een agent werkte uit wat "nabootsen" is

## Context

Een regel verwijst vaak naar een andere wet. Het is makkelijk om het antwoord van die wet als ja/nee-invoer te vragen, bijvoorbeeld
"is er een vergunning nodig?". Dan lijkt het model compleet, terwijl de andere wet niet meedoet.

## Besluit

Beslist een andere regeling, een ander artikel of een lokaal besluit iets, dan rekent de regel daarmee. Invoer is alleen:

- een feit;
- een oordeel over een open norm ([0003](0003-open-normen-als-invoer.md));
- een besluit dat niet is gevonden. Dat is dan zichtbaar verplicht in te vullen.

Kan de koppeling nog niet, dan staat er een `vereist` ([0010](0010-afhankelijkheden-in-lean.md)).

## Gevolgen

- Een fout in de ene wet kan zichtbaar worden in de andere.
- Een niet-gevonden besluit krijgt geen stille standaardwaarde. Een controle op 23 december 2026 vond standaardwaarden die een niet
  ingevuld besluit ongemerkt lieten tellen als "niet aangewezen" of "geen weigeringsgrond".
- Eén artikel uitwerken kost meer werk, omdat je ook de andere bepaling moet lezen.
