# Scheepvaartverkeerswet

BWBR0004364, toestand van 2026-06-04, [brontekst](https://wetten.overheid.nl/BWBR0004364/2026-06-04).

## Uitgewerkt

- Art. 1 en 2 (`H01/Begrippen.lean`): scheepvaartweg en bevoegd gezag (`art2_bevoegdGezag`). Lid 2 (territoriale zee) is weggelaten: Nissewaard ligt niet aan zee.
- Art. 3, 5 en 42 (`H02/Verkeerstekens.lean`): belangen, verkeerstekens en regelruimte van de gemeente.
- Art. 27 (`H07/Alcohol.lean`): varen na het drinken. De loods en lid 3 ontbreken.

## Gewijzigd sinds 2021

- Art. 1 lid 1 onder n (sinds 1 juli 2025): een Nederlands zeeschip is een zeeschip dat volgens de regels die voor Nederland gelden de vlag van het
  Koninkrijk mag voeren. Dat hangt samen met de Rijkswet nationaliteit zeeschepen. Onze regels gebruiken dit begrip niet. Er is geen overgangsrecht
  gevonden.
- Art. 32 lid 2 (sinds 4 juni 2026): het bevoegd gezag maakt de aanwijzing van opsporingsambtenaren bekend in zijn eigen publicatieblad. Over dit
  artikel hebben wij geen regel.

## Interpretatiekeuzes

- Art. 27 lid 4 is de bijzondere regel voor een klein schip: te veel gedronken hebben is daar alleen verboden als het verkeer last heeft. Letterlijk gelden lid 1 en 2 voor elk varend schip; dan voegt lid 4 niets toe (`art27_lid4_zinloos`).
