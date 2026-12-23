# Algemene plaatselijke verordening Nissewaard 2016

[Brondocument](https://lokaleregelgeving.overheid.nl/CVDR445575/3)

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024.

- [x] APV 6:4 en 6:5 lid 1 in `H01/Overgang.lean`: versie 3 gold van 9 februari 2019 tot en met 28 april 2020 (`versie3_looptijd`); de APV 2020 geldt sinds 29 april 2020 (`inwerkingtredingApv2020`).
- [x] Per lokaal besluit de oude grondslag (`OudBesluit.oud`), de overeenkomstige nieuwe (`OudBesluit.nieuw`), de grondslag die 6:5 noemt (`OudBesluit.volgensArt6_5`) en de looptijd uit de module van het besluit.
- [x] Koppelpunt APV 6:5 lid 1: `geldtAlsNieuw` en `OudBesluit.looptijd` leveren de velden van `Apv.H6.Art6_5_OudBesluit`. Alle elf onderdelen zijn overgegaan (`allesOvergegaan`); op de peildatum gelden er drie niet meer (`nietMeerOpPeildatum`).
- [ ] Bevinding: APV 6:5 lid 9 noemt voor het standplaatsenbesluit 5:18 lid 2 (aanvraagformulier); met de oude grondslag 5:17 lid 4 komt 5:18 lid 5 overeen (`art6_5_foutieveGrondslag`).
- [ ] Bevinding: het verbod op slapen in vrachtauto's (5:8a) en de aanwijzing van Staatsbosbeheer staan niet in 6:5 leden 2–9 en gelden alleen via lid 1 (`alleenViaLid1`).
- [ ] De besluiten over honden en parkeren uit 2016 berusten op de nog oudere APV Nissewaard 2015 I (CVDR359346/1). Zij liepen door via 6:5 lid 2 van de APV 2016 en daarna via 6:5 lid 1 van de APV 2020. De tekst van de APV 2015 I is niet apart gemodelleerd.
- [ ] De overige inhoud van de APV 2016 is niet geformaliseerd; op 9 februari 2024 verwijst alleen het overgangsrecht ernaar.
