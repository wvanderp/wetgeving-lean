# Aanwijzingsbesluit afwijkende sluitingstijden Nieuwjaarsnacht en Koningsnacht Nissewaard 2020

[Brondocument](https://lokaleregelgeving.overheid.nl/CVDR634952/1)

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024.

- [x] Alle artikelen in `H01/Aanwijzing.lean` (`art1_gesloten2020`, `art2_looptijd2020`), met de twee lezingen van art. 1 lid 4. Bron: Gemeenteblad 2019, 318371.
- [x] Ook het besluit voor de Nieuwjaarsnacht 2024 (Gemeenteblad 2023, 501504): `art1_gesloten2024`, `art2_looptijd2024`.
- [x] Koppelpunt APV 2:30 lid 1 (en 6:5 lid 3): `art1_afwijking` levert `gesloten` voor `Apv.H2.Art2_30_Besluit.andereTijden`; `none` betekent dat er geen besluit is. Op 9 februari 2024 gold geen van beide besluiten (`art1_nietOpPeildatum`).
- [ ] Bevinding: art. 1 lid 4 (2020) wijkt af “van het tweede lid”, dat al bepaalt dat er geen sluitingstijden zijn. Letterlijk heeft het lid geen effect (`art1_lid4_letterlijkZonderEffect`); bedoeld is vermoedelijk het derde lid (Koningsnacht).
- [ ] Bevinding: het besluit voor 2024 noemt alleen een begintijd (“gesloten vanaf 02.00 uur”); wij nemen de gewone eindtijd van APV 2:29. Het bevat ook een tekening van het centrum waarnaar de tekst niet verwijst.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:30 lid 1 → `art2_30_nieuwjaarEnKoningsnacht`, `art2_30_kan_verruimen`.
