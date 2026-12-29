# Vuurwerkbesluit

BWBR0013360, toestand van 2026-08-01, [brontekst](https://wetten.overheid.nl/BWBR0013360/2026-08-01).

Sinds 1 augustus 2026 mogen burgers geen vuurwerk van F2 of F3 meer hebben of afsteken. Dat verbod staat in art. 9.2.2.1a van de [Wet milieubeheer](../WetMilieubeheer/README.md). Dit besluit regelt de rest: wat F1 is, wie mag kopen, en wanneer de burgemeester ontheffing kan geven. F1 (fop- en schertsvuurwerk) mag het hele jaar.

## Uitgewerkt

- `H01A/Categorie.lean`: de categorieën (art. 1A.1.3). `H01A/Registratienummer.lean`: het nummer op het etiket (art. 1A.2E.1).
- `H01/Begrippen.lean`: art. 1.1.1, 1.1.2a, 1.1.3, 1.2.2 lid 3 en 8, 1.2.7 en 2.1.1. De aanwijzing van art. 2.1.1 komt uit de [Regeling aanwijzing consumentenvuurwerk](../RegelingAanwijzingConsumentenvuurwerk/README.md).
- `H02/Consumentenvuurwerk.lean`: verkopen, afsteken, hebben en vervoeren (art. 1.1.5, 1.2.4, 1.2.5 lid 2, 2.3.3–2.3.7, 3B.1 lid 1 en 3B.4 lid 1).
- `H02/Ontheffing.lean`: de ontheffing van de burgemeester (art. 2.3.2–2.3.2b).
- `H02/Aanduiding.lean`: wat er op de verpakking moet staan (art. 2.1.3 en 1A.2.1 lid 3).
- `Samenhang/Vuurwerkverbod.lean`: besluit en wet samen. `burger_alleenF1` bewijst de hoofdregel: van al het vuurwerk mag een burger alleen F1 afsteken.
- `Samenhang/FluitEnWhirl2026.lean`: batterijen en mijnen met een fluit- of whirllading zijn sinds 28 december 2026 professioneel vuurwerk, met overgangsrecht tot 1 februari 2027.
- [Scenarios/DoosCrazyPyroBox.lean](Scenarios/DoosCrazyPyroBox.lean): een echte doos F1-vuurwerk, op eerste kerstdag 2026.

## Interpretatiekeuzes

- "de situatie, bedoeld in artikel 2.3.6" (art. 3B.1 lid 1) lezen we als elk niet-bedrijfsmatig afsteken van vuurwerk, zoals vóór 1 augustus 2026. De letterlijke lezing staat ernaast (`Lezing3B_1`); zie [BEVINDINGEN.md](BEVINDINGEN.md).
- "voor iedere 25 kg vuurwerk" (art. 2.3.6) is iedere begonnen 25 kg.
- Bij F1 is een veiligheidsafstand op het etiket alleen nodig "in voorkomend geval", net als de tekst "uitsluitend buitenshuis" (art. 2.1.3 lid 2).

## Niet uitgewerkt

- De pyro-pass (hoofdstuk 4), de conformiteitsbeoordeling (hoofdstuk 1A, behalve de genoemde artikelen), de meldingen (hoofdstuk 1, paragraaf 3) en het bedrijfsmatig afsteken (hoofdstuk 3B, behalve art. 3B.1 lid 1 en 3B.4 lid 1).
- Van de voorschriften van art. 2.3.2a alleen de afstanden, de personen en het tijdvak.
