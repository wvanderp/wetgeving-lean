# Nadere regels standplaatsen Nissewaard 2023

[Brondocument](https://lokaleregelgeving.overheid.nl/CVDR701460/2)

## Hoofdstuk 5 en 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024.

- [x] Versie 2 in `H01/Standplaatsen.lean`; geldt sinds 9 december 2023, dus op 9 februari 2024. Versie 2 wijzigde alleen de kaarten van bijlage 1; de lijst met locaties is dezelfde als in versie 1.
- [x] Bijlage 1 en art. 2 (`bijlage1`, `art2_locatieToegestaan`), duur en seizoen (`art1_duurToegestaan`, `art1_lid3_inSeizoen`), aanvraag (`art4_volledig`), verdeling (`art5_gaatVoor`, `bijlage2_punten`), weigering (`art9_lid2_weigeren`), overdracht (`art8_overdraagbaar`, gekoppeld in `Apv.H1.art1_5_andersBepaald`) en gebruik (`art8_lid4_tijdig`, `art11_*`).
- [x] Koppelpunten: `voldoetAanNadereRegels` voor de nadere regels van APV 5:18 lid 5 (gekoppeld in `Apv.H5.art5_18_lid5_voldoet`) en `art4_volledig` bij `Apv.H5.art5_18_lid2_aanvraagOpFormulier`.
- [ ] Niet gevonden: het vastgestelde aanvraagformulier (`formulier = .nietGevonden`). `Formulier` blijft een parameter.
- [ ] De exacte ligging staat op kaarten; het model kent alleen de zeventien locatienamen. Bij Maaswijk lezen wij één plaats voor haring en één voor kerstbomen.
- [ ] Bevinding: de aanhef noemt 5:18 lid 2 van de APV 2020 als grondslag; de bevoegdheid tot nadere regels staat in versie 8 in lid 5.
- [ ] Bevinding: volgens de toelichting mag een seizoenskraam 's nachts alleen blijven staan bij verkoop op minstens vijf dagen per week; art. 11 lid 2 stelt die voorwaarde niet.
- [ ] Bevinding: de punten van bijlage 2 beslissen bij een beschikbare plaats alleen tussen aanvragen van dezelfde dag; de toelichting presenteert ze als de gekozen verdeelwijze.
- [ ] Niet uitgewerkt: waarneming (art. 7 leden 2–7), intrekking (art. 10) en bekendmaking van vrijkomende plaatsen (art. 6 lid 1).
