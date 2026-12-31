# Landelijk collecterooster CBF

[brontekst](https://cbf.nl/collecterooster).

## Uitgewerkt

- Rooster van 2024 in `H01/Rooster2024.lean`: 24 toegewezen weken (`rooster2024`). Bron: de [CBF-pagina zoals gearchiveerd op 10 januari 2024](https://web.archive.org/web/20240110173724/https://cbf.nl/collecterooster). Vergeleken met het gelijke rooster in [Gemeenteblad 2023, 559990](https://zoek.officielebekendmakingen.nl/gmb-2023-559990.html) (gemeente Purmerend).
- Roosters van [2025](https://cbf.nl/collecterooster?jaar=2025), [2026](https://cbf.nl/collecterooster?jaar=2026) en [2027](https://cbf.nl/collecterooster?jaar=2027): elk 23 weken, van de site van het CBF op 31 december 2026. Die van 2026 en 2027 zijn vergeleken met de lijst van de gemeente Beekdaelen.
- `H01/Toewijzing.lean`: van wie een dag is, en of hij collectevrij is.

## Bevinding

In 2027 loopt de week van het Diabetes Fonds volgens het CBF van maandag 1 tot en met zondag 7 november. Op die zondag begint ook de week van Alzheimer Nederland (`diabetesFonds2027_overlap`). De gemeente Beekdaelen laat haar op zondag 31 oktober beginnen, zoals alle andere weken.

## Niet uitgewerkt

- Van 28 december 2025 tot en met 3 januari 2026, van 27 december 2026 tot en met 2 januari 2027 en buiten 2024 tot en met 2027 geeft `collectevrij` geen antwoord: het CBF toont die dagen niet.
