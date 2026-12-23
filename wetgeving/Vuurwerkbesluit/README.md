# Vuurwerkbesluit

[Brondocument](https://wetten.overheid.nl/BWBR0013360/2024-02-09)

- [x] Bron: toestand 1 januari 2024 (`BWBR0013360_2024-01-01_0.xml`), geldend op 9 februari 2024. `H01A/Categorie.lean`: art. 1A.1.3 (F1–F4, T1, T2, met P1 en P2). `H01/Begrippen.lean`: art. 1.1.1 (vuurwerk, consumentenvuurwerk, professioneel vuurwerk, fop- en schertsvuurwerk), 1.1.2a, 1.1.3, 1.2.2 lid 3 en 8, 1.2.7 en 2.1.1. `H02/Consumentenvuurwerk.lean`: art. 1.1.5, 1.2.4, 2.3.2–2.3.7, 3B.1 lid 1 en 3B.4 lid 1. De aanwijzing van art. 2.1.1 komt uit de [Regeling aanwijzing consumentenvuurwerk](../RegelingAanwijzingConsumentenvuurwerk/README.md).
- [x] Koppelpunt APV 2:71: `art2_1_1_aangewezen (a : PyrotechnischArtikel)` zit in `Apv.H2.art2_71_consumentenvuurwerk`; het begrip is gelijk aan dat van art. 1.1.1 (`art2_71_isVuurwerkbesluit`). De verkoopdagen en het afsteektijdvak zijn vergeleken in `art2_72_heleJaar` en `art2_73_fopEnSchertsHeleJaar`.
- [x] Koppelpunt APV 4:6 lid 3: `afsteken_voorziet (f : Afsteken)` is gebruikt in `Apv.H4.Art4_6_Situatie.vuurwerkbesluit`. Het besluit voorziet als art. 2.3.6 (particulier) of art. 3B.1 (bedrijfsmatig) het afsteken regelt, ook binnen het toegestane tijdvak.
- Bevinding: APV 2:71 noemt categorie F1, F2 of F3; art. 1.1.1 van het besluit beperkt consumentenvuurwerk tot F1 en F2 en noemt F3 professioneel vuurwerk. Beide begrippen vallen in de praktijk samen, omdat alleen F1 en F2 zijn aangewezen (`art2_1_1_aangewezen_consumentenvuurwerk`).
- Bevinding: voor fop- en schertsvuurwerk gelden het afsteektijdvak en de verkoopdagen niet (art. 2.3.7). Het besluit voorziet daar niet in het geluid, zodat APV 4:6 aanvult (`fopEnScherts_nietVoorzien`). APV 2:72 en 2:73 gelden er wel voor: dat vuurwerk is ook aangewezen consumentenvuurwerk.
- [ ] Interpretatie: "de situatie, bedoeld in artikel 2.3.6" (art. 3B.1 lid 1) lezen we als elk niet-bedrijfsmatig afsteken, ook buiten het tijdvak; art. 2.3.6 verbiedt dat laatste zelf al.
- [ ] Niet uitgewerkt, omdat de APV het niet raakt: art. 1.2.5–1.2.6 en 1.3–1.4 (vervoer, reclame, meldingen, registratie), hoofdstuk 1A (conformiteit), 3A en 3B.2–3B.8. Verwijzingen naar het Besluit activiteiten leefomgeving (verkoopruimte, opslag) zijn feiten in `Verkoop`.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0013360/2024-02-09)

- [x] APV 2:71 → art. 1.1.1 en 2.1.1, categorieën en delegatie voor aanwijzing consumentenvuurwerk. Toelichting 2:71–2:73 → ook hoofdstuk 2 (verstrekking, verkoopdagen en landelijke gebruiksregels).

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 4:6 lid 3 → toepasselijke bepaling over het betrokken vuurwerk en de betrokken handeling, waaronder art. 2.3.6 over afsteken. Volg de definities en rechtstreekse uitvoeringsregels.
