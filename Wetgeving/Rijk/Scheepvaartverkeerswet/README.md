# Scheepvaartverkeerswet

BWBR0004364, toestand van 2021-07-01, [brontekst](https://wetten.overheid.nl/BWBR0004364/2024-02-09).

## Uitgewerkt

- Bron: BWB-toestand `2021-07-01_0` (geldend van 1 juli 2021 tot 1 juli 2025), uit de BWB-repository.
- Art. 1 en 2 (`H01/Begrippen.lean`): scheepvaartweg en bevoegd gezag (`art2_bevoegdGezag`). Lid 2 (territoriale zee) is weggelaten: Nissewaard ligt niet aan zee.
- Art. 3, 5 en 42 (`H02/Verkeerstekens.lean`): belangen, verkeerstekens en regelruimte van de gemeente.
- Art. 27 (`H07/Alcohol.lean`): varen na het drinken. Gelezen in de toestand van 4 juni 2026. De loods en lid 3 ontbreken.

## Interpretatiekeuzes

- Art. 27 lid 4 is de bijzondere regel voor een klein schip: te veel gedronken hebben is daar alleen verboden als het verkeer last heeft. Letterlijk gelden lid 1 en 2 voor elk varend schip; dan voegt lid 4 niets toe (`art27_lid4_zinloos`).
