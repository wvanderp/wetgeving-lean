# Aanwijzingsbesluit afwijkende sluitingstijden Nieuwjaarsnacht en Koningsnacht Nissewaard 2020

CVDR634952, [brontekst](https://lokaleregelgeving.overheid.nl/CVDR634952/1).

## Uitgewerkt

- Alle artikelen in `H01/Aanwijzing.lean` (`art1_gesloten2020`, `art2_looptijd2020`), met de twee lezingen van art. 1 lid 4. Bron: Gemeenteblad 2019, 318371.
- Ook het besluit voor de Nieuwjaarsnacht 2024 (Gemeenteblad 2023, 501504): `art1_gesloten2024`, `art2_looptijd2024`.
- Koppelpunt APV 2:30 lid 1 (en 6:5 lid 3): `art1_afwijking` levert `gesloten` voor `APVNissewaard2020.H2.Art2_30_Besluit.andereTijden`; `none` betekent dat er geen besluit is. Op 9 februari 2024 gold geen van beide besluiten (`art1_nietOpPeildatum`).
- Gekoppeld in `APVNissewaard2020/H2`: 2:30 lid 1 → `art2_30_nieuwjaarEnKoningsnacht`, `art2_30_kan_verruimen`.
