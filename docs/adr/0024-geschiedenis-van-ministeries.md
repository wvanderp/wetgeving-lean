# 0024. De geschiedenis van de ministeries volgt uit de besluiten

- **Status:** geldt
- **Datum:** 27 december 2026
- **Wie:** beheerder; de uitwerking is van een agent

## Context

De beheerder wil een graaf van alle ministeries: welke zijn samengevoegd, en waar liggen de taken. De repo volgt het recht dat nu geldt
([0023](0023-het-recht-dat-nu-geldt.md)). Een oud besluit over een ministerie is uitgewerkt, maar zonder dat besluit is niet te bewijzen waar een ministerie
vandaan komt.

## Besluit

- We nemen aan dat de ministeries van nu bestaan, en bewijzen vandaar terug.
- Elk besluit in het Staatsblad of de Staatscourant krijgt een eigen map met een uitwerking in Lean, ook als het al lang is uitgewerkt.
- Alleen een gelezen officiële tekst telt. Wat alleen in een register, krant of titellijst staat, is een bevinding.
- De tekening en de gegevens worden uit Lean gemaakt.

## Uitwerking

- De besluiten staan in `Wetgeving/Rijk/Ministeries/`, de begrippen in `Basis/Ministerie.lean` en de geschiedenis in `Bronnen/Ministeries/`.
- Een ministerie is een naam, en een taak is wat een besluit overdraagt.
- Een wet die alleen de gevolgen van een ontbrekend besluit regelt, telt mee als zij de verandering en de datum zelf noemt.

## Gevolgen

- Een ontbrekend besluit staat als gat in een stelling. Wie het vindt, moet die stelling aanpassen.
- De stand op een dag houdt rekening met terugwerkende kracht. Zij zegt dus niet wat men die dag zelf wist.
- `controleer` weigert een verouderde stamboom.

## Afgewezen alternatieven

- **Feiten uit het Actorenregister opnemen met een label voor de zekerheid.** De beheerder koos ervoor ze alleen als bevinding op te schrijven.
- **De taken uit de wetten meteen meenemen.** Dat komt later; de beheerder wilde eerst alleen de besluiten.
