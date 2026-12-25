# Wegenverkeerswet 1994

BWBR0006622, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0006622/2024-02-09).

## Uitgewerkt

- Bron: BWB-toestand `2024-01-01_0` (geldend van 1 januari tot 19 juni 2024), uit de BWB-repository.
- Art. 1 lid 1 onder b (`H01/Begrippen.lean`, `art1_lid1_b_weg` op een `Wegvak`).
- Art. 1 lid 1 onder c, e en ea: motorrijtuig, bromfiets (subonderdelen a–d en de kentekenbewijsregel) en fiets met trapondersteuning.
- Onder e noemt het gehandicaptenvoertuig zonder het te definiëren. De definitie staat in art. 1 [RVV 1990](../RVV1990/README.md) en verwijst terug naar de bromfiets. `RVV1990.art1_gehandicaptenvoertuig_vastPunt` bewijst dat de twee definities samen consistent zijn.
- Art. 2: de belangen van de verkeersregels (`Art2_Belang`), voor de vraag waar een gemeente mag aanvullen.
- Art. 5 (`H02/Verkeersgedrag.lean`, `art5_verboden` op een `Art5_Gedraging`).
- Art. 8 lid 1 tot en met 4 en 6 (`H02/Alcohol.lean`): rijden en fietsen na het drinken. Gelezen in de toestand van 1 september 2026.
- Art. 10 (wedstrijden op de weg, `art10_lid1_verboden`, met de deelnemers van lid 3) voor de toelichting bij 2:24. Art. 1 en 2 voor de toelichting bij 2:9 en 2:12.
- Art. 181 en 182 (`H11/Aansprakelijkheid.lean`, `art181_182_strafbaar`): straf voor de eigenaar of houder als de bestuurder onbekend is. Gebruikt door art. 154 lid 2 [Gemeentewet](../Gemeentewet/README.md).

## Interpretatiekeuzes

- Interpretatiekeuze onder e, subonderdelen b en c, 2°: "andere dan onder 1° genoemde motoren" gelezen als verbrandingsmotoren zonder elektrische ontsteking (zoals in Verordening (EU) 168/2013, categorieën L2e en L6e). Toets dit aan de parlementaire geschiedenis.

## Niet uitgewerkt

- Art. 8 lid 5: drugs, en drugs samen met alcohol.
- Art. 1 lid 1 onder d (aanhangwagen) en leden 2–3 (bezitter, kentekenhouder als eigenaar) zijn niet uitgewerkt.
