# Beleid sluitingstijden openbare inrichtingen Nissewaard

[Brondocument](https://lokaleregelgeving.overheid.nl/CVDR427013/1)

## Hoofdstuk 2

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024.

- [x] Alle artikelen in `H01/Sluitingstijden.lean`. Bron: Gemeenteblad 2016, 168757; geldt sinds 3 december 2016 en op 9 februari 2024 (`art10_geldtOpPeildatum`). Categorieën en gebieden (`Inrichting`), sluitingstijden (`art3_gesloten`, `art5_gesloten`, `gesloten`), terrassen (`art3_lid4_terrasOpen`), incidentele ontheffing (`art4_art6_grens`), afkoelhalfuur (`art7_lid2_geldt`, `art7_nageleefd`), drive-through (`art8_driveThrough24uur`).
- [x] Koppelpunt APV 2:29 lid 3 en 4: `art4_art6_binnenBeleid` vervangt `incidenteel` in `Apv.H2.Art2_29_Lid3_Ontheffing`; `art10_geldtOpPeildatum` vult `beleidIncidenteleOntheffingVastgesteld` in `Apv.H2.art2_29_lid4_nageleefd`.
- [ ] Bevinding: het beleid noemt eigen sluitingstijden (art. 3 en 5) die afwijken van APV 2:29 leden 1, 2, 5 en 6, zoals 07.00 in plaats van 06.00 uur door de week in het horecaconcentratiegebied, 22.00 uur voor snackbars in de dorpen en terrassen om 01.00 in plaats van 02.00 uur in het weekend. APV 2:29 lid 4 geeft alleen een bevoegdheid tot beleid over ontheffingen. Een beleidsregel kan het verbod niet uitbreiden; voor de handhaving gelden de tijden van de APV.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:29 lid 3 en 4 → `art2_29_lid4_binnenBeleid`, `art2_29_lid4_nageleefd`.
- [ ] Bevinding: Heenvliet staat in art. 2, 4 en 7, maar ontbreekt in het verbod van art. 3 lid 1 en 4 (`art3_heenvlietOntbreekt`).
- [ ] Bevinding: art. 5 lid 3 noemt voor de overige wijken van Spijkenisse en Hekelingen geen sluitingstijd op zondag (`art5_lid3_zondagOntbreekt`).
- [ ] Bevinding: het afkoelhalfuur valt in de dorpen ná en in het horecaconcentratiegebied vóór het sluitingsuur (`art7_afkoelhalfuurVerschil`), terwijl art. 1 het “aansluitend na” het sluitingsuur legt.
- [ ] Of een inrichting binnen het horecaconcentratiegebied ligt (kaart 01-60-1333), blijft een van de kaart af te lezen feit.
