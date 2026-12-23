# Landelijk collecterooster CBF

[Brondocument](https://cbf.nl/collecterooster)

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024.

- [x] Rooster van 2024 in `H01/Rooster2024.lean`: 24 toegewezen weken (`rooster2024`). Bron: de [CBF-pagina zoals gearchiveerd op 10 januari 2024](https://web.archive.org/web/20240110173724/https://cbf.nl/collecterooster); de huidige pagina toont 2024 niet meer. Vergeleken met het gelijke rooster in [Gemeenteblad 2023, 559990](https://zoek.officielebekendmakingen.nl/gmb-2023-559990.html) (gemeente Purmerend).
- [x] Koppelpunten APV 5:13 lid 3: `toegewezen` voor `cbfRoosterEnPeriode` (onder b) en `collectevrij` voor de collectevrije periode in `lokaalAlgemeenNutCollectevrij` (onder c). Zij sluiten elkaar uit (`collectevrij_nietToegewezen`).
- [ ] Het rooster beslaat 31 december 2023 t/m 28 december 2024. Voor andere jaren geeft `collectevrij` geen antwoord.
- [ ] Niet gevonden: een collecterooster of roosterbesluit van Nissewaard zelf. De APV verwijst rechtstreeks naar het landelijke rooster.
- [ ] Bevinding: de CBF-weken beginnen op zondag; APV 5:13 lid 4 onder a staat inzamelen alleen van maandag tot en met zaterdag toe. Van elke toegewezen week zijn dus zes dagen bruikbaar.
