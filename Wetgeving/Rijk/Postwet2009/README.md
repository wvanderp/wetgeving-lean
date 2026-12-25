# Postwet 2009

BWBR0025572, toestand van 2019-01-01, [brontekst](https://wetten.overheid.nl/BWBR0025572/2019-01-01).

De wet verplicht één bedrijf, nu PostNL, om overal in Nederland brieven en pakketten te vervoeren: de universele postdienst. Hoelang een postzegel geldig is, regelt zij niet. Dat staat in de voorwaarden van PostNL.

## Uitgewerkt

- `H01/Stukken.lean` en `H01/Begrippen.lean`: brief, poststuk en verlener (art. 2). De andere poststukken komen uit het [Postbesluit 2009](../Postbesluit2009/README.md).
- `H02/Briefgeheim.lean`: het briefgeheim en het openen van onbestelbare post (art. 4 en 5), bewezen tegen art. 13 van de [Grondwet](../Grondwet/README.md).
- `H04/UniverselePostdienst.lean`: welke stukken eronder vallen (art. 16 lid 1, 2 en 5).
- `H04/Uitvoering.lean`: vervoeren of weigeren (art. 18 en 19), met de maten uit de [Postregeling 2009](../Postregeling2009/README.md).
- `H04/Tarieven.lean`: tarieven en voorwaarden (art. 24 en 27 lid 1).
- `H06/Postzegels.lean`: wie postzegels met "Nederland" mag maken (art. 36 lid 1). Vervalsen en hergebruiken staan in het [Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md), `Samenhang/Postzegels.lean`.
- `H14/Overgangsrecht.lean`: de aanwijzing van de verlener (art. 84), met het [aanwijzingsbesluit](../AanwijzingVerlenerUniverselePostdienst2009/README.md).
- [Scenarios/DecemberzegelsVanVorigJaar.lean](Scenarios/DecemberzegelsVanVorigJaar.lean): zijn de decemberzegels van 2025 nog te gebruiken op eerste kerstdag 2026?

## Interpretatiekeuzes

- Een bedrijf dat volgens art. 84 is aangewezen, is een verlener van de universele postdienst. De letterlijke lezing van art. 2 lid 1 onder g staat ernaast (`Lezing2g`); zie [BEVINDINGEN.md](BEVINDINGEN.md).

## Niet uitgewerkt

- Marktmacht (hoofdstuk 3A), de tariefruimte (art. 25), aansprakelijkheid (art. 29), brievenbussen langs de weg (art. 34), toezicht en boetes (hoofdstuk 7) en buitengewone omstandigheden (hoofdstuk 11).
- Van art. 16: boeken naar het buitenland (lid 2 onder b), aangetekende stukken en stukken met aangegeven waarde (lid 3) en de Wereldpostunie (lid 4).
- Afmetingen van post naar het buitenland; die volgen uit de akten van de Wereldpostunie.
