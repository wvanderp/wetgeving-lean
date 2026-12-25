# Opiumwet

BWBR0001941, toestand van 2026-11-26, [brontekst](https://wetten.overheid.nl/BWBR0001941/2026-11-26).

## Uitgewerkt

- Bron: toestand 26 november 2026 (`BWBR0001941_2026-11-26_0.xml`). `H01/Lijsten.lean`: de tabellen van lijst I en II met de paddo's, met een script uit de XML gehaald. `H01/Middelen.lean`: art. 1 lid 1 en 2 (substantie, preparaat, middel, zouten, stofgroep), 2, 2a met lijst IA, 3, 3a lid 5, 10–11b (welke strafbepaling en welke straf) en 13 lid 1–2 (misdrijf of overtreding). `H01/Sluiting.lean`: art. 13b.

## Gewijzigd sinds de toestand van 12 september 2023

- Nieuw zijn art. 2a en lijst IA: hele stofgroepen zijn verboden, met straffen in art. 10b en 10c. Art. 13 en 13b noemen ze ook.
- Art. 11 lid 2: geldboete van de vijfde in plaats van de vierde categorie.
- Lijst I kreeg 21 stoffen erbij, waaronder HHC en 3-MMC; 3-MMC ging van lijst II af. Lijst II kreeg bromazolam en carisoprodol erbij.
- Van art. 3b, 3c en 6 is bekeken wat er verandert (zij noemen nu ook art. 2a); zij hebben geen eigen regel.

## Interpretatiekeuzes

- of een stof binnen een stofgroep van lijst IA valt, is een feit (`Waar.stofgroep`). De scheikundige omschrijving van die groepen staat niet in Lean.
- art. 10b lid 3 is een misdrijf, hoewel art. 13 het niet noemt; zie [BEVINDINGEN.md](BEVINDINGEN.md).
- een sluitingsbesluit geldt tot het vervalt, ook als de bevoegdheid bij nader inzien ontbrak. `Gemeentewet.Art174a_Besluit.geslotenOp` eist daarentegen een rechtmatig besluit; `Sluitingsbesluit.rechtmatig` is hier een apart predicaat.
