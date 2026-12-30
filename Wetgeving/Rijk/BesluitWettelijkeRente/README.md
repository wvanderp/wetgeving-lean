# Besluit vaststelling wettelijke rente

BWBR0047640, toestand van 2026-01-01, [brontekst](https://wetten.overheid.nl/BWBR0047640/2026-01-01).

Het besluit stelt de wettelijke rente van art. 6:119 en 6:120 [BW](../BurgerlijkWetboek/README.md) vast.

## Uitgewerkt

- `H01/Rente.lean`: art. 1, met de rentevoeten sinds 1 januari 2023: 4%, 6% (1 juli 2023), 7% (2024), 6% (2025) en 4% (2026). Elk percentage komt uit de toestand van die dag.

## Wat ontbreekt

- De rente van vóór 2023 stond in een ander besluit (BWBR0002744), dat is ingetrokken. `art1_wettelijkeRente` geeft voor die dagen 0.
- Art. 2 en 3 (intrekking en inwerkingtreding) hebben geen regel.
- De wettelijke handelsrente (art. 6:120 lid 2 BW) staat niet in dit besluit.
