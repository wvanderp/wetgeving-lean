# Waterschapsverordening Hollandse Delta

CVDR706094, [brontekst](https://lokaleregelgeving.overheid.nl/CVDR706094/11).

## Uitgewerkt

- `H02/Waterstaatswerken.lean`: art. 1.3, 1.8, 1.14, 2.2, 2.126–2.128, 2.132 en 2.159 (steigers, werken, recreatief varen), en het overgangsrecht van art. 7.1 lid 4.
- `Samenhang/Waterschapswet.lean`: waarop de verordening steunt. Zij is medebewind op grond van art. 2.5 [Omgevingswet](../../../Rijk/Omgevingswet/README.md), geen eigen keur van art. 78
  [Waterschapswet](../../../Rijk/Waterschapswet/README.md); de regels over wegen bestaan alleen omdat de provincie dit waterschap wegen laat beheren.
- `H05/Wegen.lean`: art. 1.5, 5.12, 5.49–5.51 en 5.53 (uitwegen, gebruik van de weg, stallen).

## Gewijzigd sinds versie 2

Het register kan hier geen artikelen vergelijken; dat is op 26 december 2026 met de hand gedaan voor alles waarover wij regels hebben. Bijna alles komt uit versie 9,
die op 10 augustus 2026 inging.

- **Nieuwe nummers.** 1.13 is nu 1.14, 2.123 is 2.126, 2.124 is 2.127, 2.125 is 2.128, 2.129 is 2.132, 5.45 is 5.49 en 5.46 is 5.50.
- **De zorgplicht (1.8) beschermt nu ook wegen en waterstaatswerken.** Langs een waterschapsweg wijkt de APV daardoor voor elke activiteit.
- **Elk werk is vergunningplichtig** (2.126), niet alleen een werk in het profiel van vrije ruimte. Voor bouwwerken staat dat apart in 2.159.
- **Elektrisch varen is vergunningplichtig** (2.132), net als varen met een verbrandingsmotor.
- **Voertuigen stallen langs een waterschapsweg is verboden** (5.51), en easypath-verharding vraagt een vergunning (5.42).
- Art. 2.2 (steigers), 1.3 (gebieden) en 5.12 (uitwegen) stellen dezelfde eisen als eerst.

## Interpretatiekeuzes

- De zorgplicht van art. 1.8 telt mee als regel, dus elke activiteit in het beperkingengebied van een waterstaatswerk of weg is geregeld. De engere lezingen zijn
  `art2_128_inhoudelijkeRegels` en `art5_49_inhoudelijkeRegels`.
- Voor steigers gaat art. 2.2 voor op het vangnet van art. 2.126 (`art2_126_steiger`).
- "Beperkingengebied waterkering en beperkingengebied oppervlaktewaterlichaam" (2.126 lid 1) lezen wij als het hele beperkingengebied van een waterstaatswerk.

## Niet uitgewerkt

- Hoofdstuk 3, 4 en 6, en de afdelingen van hoofdstuk 2 en 5 die geen APV-norm raken. Nieuw daarin zijn onder meer dijkgraslanden (2.19.5), wegbermen bij
  waterstaatswerken (2.19.6) en objecten bij wegen (5.35–5.40).
- Een evenement langs een waterschapsweg (5.6) heeft geen eigen activiteit in het model.
