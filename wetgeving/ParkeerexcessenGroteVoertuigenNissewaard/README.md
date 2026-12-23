# Aanwijzingsbesluit parkeerexcessen grote voertuigen Nissewaard 2016

[Brondocument](https://lokaleregelgeving.overheid.nl/CVDR404478/1)

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024.

- [x] Art. 1–6 in `H01/Aanwijzing.lean`. Bron: [Gemeenteblad 2016, 54634](https://zoek.officielebekendmakingen.nl/gmb-2016-54634.html); geldt sinds 3 mei 2016 zonder einddatum, ook op 9 februari 2024 (APV 6:5 lid 8).
- [x] Koppelpunten: `art4_aangewezen` voor APV 5:8 lid 2 en `art5_aangewezen` voor 5:8a, gekoppeld in `Apv.H5` (`Parkeren.lean`).
- [ ] Bevinding: op de Mosterweg (Spijkenisse) en de Meeuwenoordlaan (Zuidland) mag een vrachtauto worden geparkeerd, maar niet om erin te slapen (`art4_art5_parkerenMaarNietSlapen`).
- [ ] Niet gevonden: een aanwijzing voor APV 5:8 lid 1 (uiterlijk aanzien); `lid1_aanwijzing = .nietGevonden`. De besluiten voor lid 1 zijn een parameter (`Aanwijzingsbesluit`).
