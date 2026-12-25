# 0021. Wetten over dezelfde persoon rekenen met dezelfde persoon

- **Status:** geldt
- **Datum:** 25 december 2026
- **Wie:** plan van een agent, akkoord van de beheerder; de agent week bij de uitvoering af van het plan

## Context

Een persoon was op meerdere plekken in de repo apart gedefinieerd. Of iemand van het kiesrecht was uitgesloten, was in de Kieswet een
ja/nee-veld. De Grondwet leidde het af uit veroordelingen. Dat beide op hetzelfde uitkomen, was een aanname in een bewijs.

## Besluit

De Kieswet, de Gemeentewet en de Grondwet rekenen bij kiesrecht en raadslidmaatschap met dezelfde persoon: het bestaande type uit
[de Kieswet](../../Wetgeving/Rijk/Kieswet/HB/Kiesrecht.lean). Of iemand van het kiesrecht is uitgesloten, is geen invoer meer. Het volgt
uit het strafvonnis, volgens het Wetboek van Strafrecht.

## Gevolgen

- Je kunt één persoon door vier wetten volgen, zie
  [Raadszetel.lean](../../Wetgeving/Rijk/Gemeentewet/Samenhang/Raadszetel.lean).
- De koppeling leverde een bevinding op: de Kieswet controleert niet zelf of de straf hoog genoeg was voor uitsluiting.
- Andere wetten hebben nog hun eigen model van een persoon. Dat is geen fout zolang zij niet over hetzelfde gaan. Doen zij dat wel, dan
  is dit het voorbeeld.

## Afgewezen alternatieven

- **Een nieuw, algemeen type voor een persoon.** Dit was het plan. De agent bouwde voort op het type van de Kieswet en vertaalt dat
  naar de Grondwet.
