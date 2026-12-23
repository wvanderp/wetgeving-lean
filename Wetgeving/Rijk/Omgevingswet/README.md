# Omgevingswet

BWBR0037885, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0037885/2024-02-09).

## Uitgewerkt

- Vergunningplicht voor omgevingsplanactiviteiten en de hoofdregel voor het bevoegd gezag bij een enkelvoudige aanvraag in [art. 5.1 lid 1 a en 5.8](H05/Vergunning.lean). Het algemene overgangscriterium staat in [art. 22.8](H22/Overgangsrecht.lean).
- Bijlage A uitgebreid met weg, waterstaatswerk, beperkingengebied (`Gebied`), houtopstand en vellen; art. 1.2, 1.7, 1.7a en 1.8 (algemene zorgplicht) in [Begrippen](H01/Begrippen.lean).
- Omgevingsplan en voorbereidingsbesluit: art. 2.4, 2.7, 4.1, 4.2, 4.4, 4.14 en 22.1 in [Omgevingsplan](H02/Omgevingsplan.lean). "Strijd met het omgevingsplan" is een berekening over planregels.
- [Voorzieningen](H04/Voorzieningen.lean): `apv4_6_voorziet`, `apv4_6a_voorziet`, `apv4_6b_voorziet`, `apv4_13_voorziet`.
- [Voorzieningen](H04/Voorzieningen.lean): `beperkingengebied_rijksregels` (5:20, 5:24, 5:25, 5:30), `apv5_25_voorziet`, `apv5_32_voorziet`.
- Op straat voorziet de wet nooit in hinder door geluid of dieren (`overlast_op_straat_niet_voorzien`).

## Interpretatiekeuzes

- een beperkingengebied zonder regels is geen beperkingengebied; art. 10 "voorziet" pas als er een gedoogplicht *bestaat*, niet al als zij kan worden opgelegd.
