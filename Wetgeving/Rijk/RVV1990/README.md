# Reglement verkeersregels en verkeerstekens 1990

BWBR0004825, toestand van 2023-07-01, [brontekst](https://wetten.overheid.nl/BWBR0004825/2024-02-09).

## Uitgewerkt

- Bron: BWB-toestand `2023-07-01_0` (geldend van 1 juli 2023 tot 1 juli 2024), uit de BWB-repository.
- Art. 1 (`H01/Begrippen.lean`): voertuigen, motorvoertuigen, gehandicaptenvoertuig, parkeren, vrachtauto, bestelauto en rijbaan. Een `RVV1990.Voertuig` bevat de kenmerken van de [Wegenverkeerswet 1994](../Wegenverkeerswet1994/README.md) (`wvw`); de bromfiets en de fiets met trapondersteuning komen daaruit.
- Gehandicaptenvoertuig en Wvw-bromfiets verwijzen naar elkaar; `art1_gehandicaptenvoertuig_vastPunt` bewijst dat de gekozen volgorde aan beide definities voldoet.
- Welke andere hulpverleningsdiensten de minister heeft aangewezen: `art29_dienst` in de [Regeling optische en geluidssignalen 2009](../RegelingOptischeEnGeluidssignalen2009/README.md) bepaalt de invoer van `andereHulpverleningsdienst`.

## Interpretatiekeuzes

- "gemotoriseerde voertuigen" in de definitie van motorvoertuig gelezen als gemotoriseerde vervoermiddelen, omdat "voertuigen" zelf de motorvoertuigen opsomt. "Fiets" en "wagen" zijn ongedefinieerd en dus invoer.
