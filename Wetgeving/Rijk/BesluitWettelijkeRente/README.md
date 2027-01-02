# Besluit vaststelling wettelijke rente

BWBR0047640, toestand van 2027-01-01, [brontekst](https://wetten.overheid.nl/BWBR0047640/2027-01-01).

Het besluit stelt de wettelijke rente van art. 6:119 en 6:120 [BW](../BurgerlijkWetboek/README.md) vast.

## Uitgewerkt

- `H01/Rente.lean`: art. 1, met de rentevoeten sinds 1 januari 2023: 4%, 6% (1 juli 2023), 7% (2024), 6% (2025), 4% (2026) en 5% (2027). Elk percentage komt uit de toestand van die dag. De verhoging per 1 januari 2027 staat in [Stb. 2026, 447](https://zoek.officielebekendmakingen.nl/stb-2026-447.html).

## Wat ontbreekt

- De rente van vóór 2023 stond in een ander besluit (BWBR0002744), dat is ingetrokken. `art1_wettelijkeRente` geeft voor die dagen 0.
- Art. 2 en 3 (intrekking en inwerkingtreding) hebben geen regel.
- De wettelijke handelsrente (art. 6:120 lid 2 BW) staat niet in dit besluit.

## Breekproef

Op 2 januari 2027 zijn alle 25 mutaties van de regeling geprobeerd. De eerste ronde ving er 22.
Daarna zijn de ingangsdag van de verhoging in 2024 en het jaar van de eerste bekendmaking getoetst.
Bij de herhaling werden alle 25 mutaties gevangen.
