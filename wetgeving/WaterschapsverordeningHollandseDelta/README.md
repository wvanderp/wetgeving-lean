# Waterschapsverordening Hollandse Delta

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[CVDR706094 versie 2, geldend op de peildatum](https://lokaleregelgeving.overheid.nl/CVDR706094/2)

Versie 2 gold van 2 januari tot en met 6 juni 2024.

- [x] APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4, bij een weg → **koppelpunt** `art5_45_regelsGesteld` (`H05/Wegen.lean`), met `art5_12_vergunningplicht` voor uitwegen en `art5_46_vergunningplicht` in het algemeen.
- [x] APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3 en 2:46 lid 2, bij een waterstaatswerk → **koppelpunt** `art1_8_art2_124_regelsGesteld` (`H02/Waterstaatswerken.lean`).
- [ ] Interpretatiekeuze: bij waterstaatswerken telt de zorgplicht van art. 1.8 mee als regel, dus elke activiteit in het gebied is geregeld (enger: `art2_125_inhoudelijkeRegels`). Bij wegen kan dat niet, omdat art. 1.8 alleen het watersysteem beschermt; daar moet hoofdstuk 5 de activiteit zelf noemen.
- [ ] Of rijden zonder rubberbanden over een berm (APV 2:46) "gebruik in strijd met het doel" van de weg is (art. 5.46 lid 1), is een oordeel over de feiten.
- [x] Bevinding: bijenkasten in de berm (APV 2:64) vallen onder "dieren hebben" in art. 5.46 lid 4. Gekoppeld in `Apv.H2.art2_64_lid4_wegregels`.
- [ ] De begrenzing (bijlage III) is alleen als geografisch informatieobject beschikbaar; de ligging is een feit. Niet uitgewerkt zijn hoofdstuk 3, 4 en 6 en de afdelingen van hoofdstuk 2 en 5 die geen APV-norm raken.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:24 lid 4 en 5:25 lid 3 → **koppelpunt** `art1_8_art2_124_regelsGesteld` is gekoppeld in `Apv.Beperkingengebiedactiviteit.regelsWaterstaatswerk`. Steigers: `art2_2_vergunningplicht`; ook een steiger die alleen gemeld hoeft te worden is geregeld (`art2_4_gemelde_steiger`).
- [x] Bevinding (`Apv.Beperkingengebiedactiviteit.regelsRijkOfProvincie`: telt niet mee): APV 5:6 lid 3 en 5:20 lid 1 noemen de waterschapsverordening niet, hoewel art. 5.6 lid 6 standplaatsen langs waterschapswegen vergunningplichtig maakt. APV 5:20 wijkt daar alleen als de verordening telt als regel "krachtens de Omgevingswet". Vraag dit na bij de gemeente.
