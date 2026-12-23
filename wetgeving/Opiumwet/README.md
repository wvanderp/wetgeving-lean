# Opiumwet

[Brondocument](https://wetten.overheid.nl/BWBR0001941/2024-02-09)

- [x] Bron: toestand 12 september 2023 (`BWBR0001941_2023-09-12_0.xml`), geldend op 9 februari 2024. `H01/Lijsten.lean`: de tabellen van lijst I en II met de paddo's, met een script uit de XML gehaald. `H01/Middelen.lean`: art. 1 lid 1 en 2 (substantie, preparaat, middel, zouten), 2, 3, 3a lid 5, 10, 11 en 13 lid 1–2 (welke strafbepaling, misdrijf of overtreding). `H01/Sluiting.lean`: art. 13b.
- [x] Koppelpunt APV 2:30 lid 2: `art13b_voorziet (f : Art13b_Feiten)` vervangt `opium13bVoorziet` in `Apv.H2.art2_30_kanBesluiten` en `opium13b` in `Apv.H2.art2_30_gesloten`.
- [x] Gekoppeld: APV 2:41 lid 2 (`Apv.H2.art2_41_lid2_gesloten` gebruikt `Sluitingsbesluit.geslotenOp`). APV 2:28b lid 2 onder e: `Sluitingsbesluit.geslotenGeweest` (begin = drie jaar voor de aanvraag, eind = de aanvraag).
- [x] Koppelpunt APV 2:74–2:74c (`Apv.H2.Drugswaar`): `art2_3_middel (w : Waar)` voor "middelen als bedoeld in de artikelen 2 en 3"; "daarop gelijkende waar" blijft een feit van de APV.
- [x] Koppelpunt APV 3:7 lid 1 onder h en i: een veroordeling "wegens overtreding van bepalingen bij of krachtens de Opiumwet" noemt een `Strafbepaling`; `art13_misdrijf` levert het veld `misdrijf` van `Apv.H3.Veroordeling`. Gekoppeld in `Apv.H3.Feit.misdrijf` en `Feit.genoemdInOnderI`.
- Bevinding: art. 13b noemt geen sluiting maar een last onder bestuursdwang, en kent geen maximale duur. Art. 174a Gemeentewet noemt sluiting wel. APV 2:28b en 2:41 ("krachtens artikel 13b gesloten") veronderstellen dat de last sluiting inhoudt.
- [ ] Interpretatie: een sluitingsbesluit geldt tot het vervalt, ook als de bevoegdheid bij nader inzien ontbrak. `Gemeentewet.Art174a_Besluit.geslotenOp` eist daarentegen een rechtmatig besluit; `Sluitingsbesluit.rechtmatig` is hier een apart predicaat.
- Bevinding: APV 2:28b lid 2 onder e telt elke sluiting op grond van art. 13b mee, ook van een inrichting waar de exploitant niets met de drugs te maken had; de wet vraagt voor de sluiting geen verwijtbaarheid.
- [ ] Niet onderzocht: of op 9 februari 2024 een ministeriële aanwijzing op grond van art. 3a lid 5 gold (feiten `spoedaanwijzingArt2`/`Art3`). De generieke groepen onder lijst I zijn een feit (`groepLijstI`). Grote hoeveelheid (art. 11 lid 5) staat in een AMvB en is een feit van `Schuld`. De ontheffingen (art. 6–8i) en handhavingsbevoegdheden (art. 8j–9a) raakt de APV niet.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0001941/2024-02-09)

- [x] APV 2:28b lid 2 e, 2:30 lid 2 en 2:41 lid 2 → art. 13b, bevoegdheid en objecten van sluiting. 2:74–2:74c → art. 2–3 en lijsten I en II; vergelijk de toelichting bij afdelingen 4, 6A, 8 en 11.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:30 lid 2 → `art2_30_lid2_opiumwetVoorziet`; 2:28b lid 2 e → `Art2_28b_Sluiting.opiumwet`, `art2_28b_lid2e_eerdereSluiting`.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:7 lid 1 i → de overtreden bepalingen bij of krachtens de Opiumwet per uitspraak of strafbeschikking, waaronder art. 2–3 en de strafbepalingen die daaraan zijn gekoppeld.
