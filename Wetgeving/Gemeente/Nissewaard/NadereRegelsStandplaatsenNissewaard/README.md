# Nadere regels standplaatsen Nissewaard 2023

CVDR701460, [brontekst](https://lokaleregelgeving.overheid.nl/CVDR701460/2).

## Uitgewerkt

- Versie 2 in `H01/Standplaatsen.lean`; geldt sinds 9 december 2023, dus op 9 februari 2024. Versie 2 wijzigde alleen de kaarten van bijlage 1; de lijst met locaties is dezelfde als in versie 1.
- Bijlage 1 en art. 2 (`bijlage1`, `art2_locatieToegestaan`), duur en seizoen (`art1_duurToegestaan`, `art1_lid3_inSeizoen`), aanvraag (`art4_volledig`), verdeling (`art5_gaatVoor`, `bijlage2_punten`), weigering (`art9_lid2_weigeren`), overdracht (`art8_overdraagbaar`, gekoppeld in `APVNissewaard2020.H1.art1_5_andersBepaald`) en gebruik (`art8_lid4_tijdig`, `art11_*`).
- Koppelpunten: `voldoetAanNadereRegels` voor de nadere regels van APV 5:18 lid 5 (gekoppeld in `APVNissewaard2020.H5.art5_18_lid5_voldoet`) en `art4_volledig` bij `APVNissewaard2020.H5.art5_18_lid2_aanvraagOpFormulier`.

## Niet uitgewerkt

- Niet gevonden: het vastgestelde aanvraagformulier (`formulier = .nietGevonden`). `Formulier` blijft een parameter.
- De exacte ligging staat op kaarten; het model kent alleen de zeventien locatienamen. Bij Maaswijk lezen wij één plaats voor haring en één voor kerstbomen.
- Niet uitgewerkt: waarneming (art. 7 leden 2–7), intrekking (art. 10) en bekendmaking van vrijkomende plaatsen (art. 6 lid 1).
