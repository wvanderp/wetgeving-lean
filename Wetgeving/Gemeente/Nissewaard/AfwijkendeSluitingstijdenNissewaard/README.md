# Aanwijzingsbesluiten afwijkende sluitingstijden Nissewaard

Voor de Nieuwjaarsnacht van 2027 geldt CVDR769092, [brontekst](https://lokaleregelgeving.overheid.nl/CVDR769092/1).

## Uitgewerkt

| Nacht | Besluit | Gesloten vanaf |
|---|---|---|
| Nieuwjaarsnacht en Koningsnacht 2020 | [CVDR634952](https://lokaleregelgeving.overheid.nl/CVDR634952/1), Gemeenteblad 2019, 318371 | geen sluiting; Koningsnacht 03.00 uur |
| Nieuwjaarsnacht 2024 | [CVDR704326](https://lokaleregelgeving.overheid.nl/CVDR704326/1), Gemeenteblad 2023, 501504 | 02.00 uur |
| Nieuwjaarsnacht 2025 | [CVDR726061](https://lokaleregelgeving.overheid.nl/CVDR726061/1), Gemeenteblad 2024, 457408 | 04.00 uur |
| Nieuwjaarsnacht 2026 | [CVDR748302](https://lokaleregelgeving.overheid.nl/CVDR748302/1), Gemeenteblad 2025, 521199 | 04.00 uur |
| Nieuwjaarsnacht 2027 | [CVDR769092](https://lokaleregelgeving.overheid.nl/CVDR769092/1), Gemeenteblad 2026, 526417 | 04.00 uur |

- `H01/Aanwijzing.lean`: alle artikelen, met de twee lezingen van art. 1 lid 4 van 2020.
- Koppelpunt APV 2:30 lid 1 (en 6:5 lid 3): `art1_afwijking` levert `gesloten` voor `APVNissewaard2020.H2.art2_30_nieuwjaarEnKoningsnacht`; `none` betekent dat de gewone tijden gelden.
- `Samenhang/Festiviteiten.lean`: de sluitingstijd naast het geluid in dezelfde nacht.

## Interpretatiekeuzes

- De besluiten sinds 2024 noemen geen eindtijd; wij nemen 06.00 uur, de gewone eindtijd van APV 2:29.
- In 2025 en 2027 spreken "één uur" langer en "gesloten vanaf 04:00 uur" elkaar tegen. Wij volgen het tijdstip: dat is het duidelijkst, het staat er zonder rekenwerk, en het festiviteitenbesluit voor 2027 noemt ook 04.00 uur. De andere lezing is dat het om 02.00 uur dicht moet.

## Niet uitgewerkt

- De besluiten voor 2019 en eerder. Voor 2021, 2022 en 2023 is in CVDR geen besluit gevonden.
