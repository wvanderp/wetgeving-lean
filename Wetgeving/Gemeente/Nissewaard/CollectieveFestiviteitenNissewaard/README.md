# Aanwijzingsbesluiten collectieve festiviteiten Nissewaard

Elk jaar neemt het college een nieuw besluit. In 2026 geldt CVDR747819, [brontekst](https://lokaleregelgeving.overheid.nl/CVDR747819/1); vanaf 1 januari
2027 geldt CVDR769033, [brontekst](https://lokaleregelgeving.overheid.nl/CVDR769033/1).

## Uitgewerkt

| Jaar | Besluit | Bekendgemaakt | In Lean |
|---|---|---|---|
| 2020 | [CVDR634953](https://lokaleregelgeving.overheid.nl/CVDR634953/1), genoemd in APV 6:5 lid 7 | Gemeenteblad 2019, 318374 | `art1_besluit2020` |
| 2024 | [CVDR703909](https://lokaleregelgeving.overheid.nl/CVDR703909/1) | Gemeenteblad 2023, 496036 | `art1_besluit2024` |
| 2025 | [CVDR726038](https://lokaleregelgeving.overheid.nl/CVDR726038/1) | Gemeenteblad 2024, 456771 | `art1_besluit2025` |
| 2026 | [CVDR747819](https://lokaleregelgeving.overheid.nl/CVDR747819/1) | Gemeenteblad 2025, 512068 | `art1_besluit2026` |
| 2027 | [CVDR769033](https://lokaleregelgeving.overheid.nl/CVDR769033/1) | Gemeenteblad 2026, 524460 | `art1_besluit2027` |

- `besluiten` bevat ze allemaal. Welk besluit geldt, volgt uit de dag: op 1 januari 2027 schakelt het model vanzelf over (`besluiten_perDag`).
- Koppelpunt APV 4:2 leden 1 b, 3, 4 en 6: `Besluit.aangewezen` (plaats, datum, minuut) en `Besluit.tijdigBekendgemaakt`. De APV rekent met alle besluiten in `APVNissewaard2020.H4.art4_2_aanwijzingen`.

## Niet uitgewerkt

- “Woonplaats” in de tabel lezen wij als de kern; het gebied is niet nader begrensd.
- De besluiten voor 2021, 2022 en 2023 (CVDR648463, CVDR665435 en CVDR682825).
