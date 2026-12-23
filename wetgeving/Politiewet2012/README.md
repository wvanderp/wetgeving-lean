# Politiewet 2012 en historische Politiewet 1993

## Lean-model

[H01/Politie.lean](H01/Politie.lean): art. 1 lid 1 b met 25 lid 1, 2, 3 en 8. [H02/Gezag.lean](H02/Gezag.lean): art. 11,
12 en 13 lid 1 (BWB-toestand 2023-02-18_0).

- [x] Koppelpunten: `functionarisNationalePolitie : Aanstelling → Bool` ("functionarissen van de Nationale Politie",
  APV 6:2 lid 1), `art2_ambtenaarVanPolitie` ("politieambtenaar", APV 3:20, 5:13 en 5:33), `art11_12_gezag` en
  `art13_driehoeksoverleg` (overleg in art. 151b, 151c en 154b [Gemeentewet](../Gemeentewet/README.md)).
- [ ] Koppelen (fase 2): `Apv.H6.Functie.politie` en de parameter `politieambtenaar` van
  `Apv.H3.art3_20_magVerwijderingsbevelGeven`.
- Bevinding: APV 6:2 maakt ook technisch en administratief personeel van de politie toezichthouder; de tekst beperkt de
  groep niet tot ambtenaren met een politietaak. De rijksrecherche en de Koninklijke marechaussee vallen erbuiten.
- De historische Politiewet 1993 staat alleen in de toelichting en is geen afhankelijkheid van een norm.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0031788/2024-02-09) · [Historische tekst](https://wetten.overheid.nl/BWBR0006299/2012-12-31)

- [x] APV 2:74b lid 3 → art. 2, ambtenaar van politie (`Apv.H2.art2_74b_lid3_bevelPlicht`).
- [x] APV Toelichting 2:1, 2:48 en 2:74b → algemene politietaak in art. 3 Politiewet 2012, historisch art. 2 Politiewet 1993.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:20 → art. 2–3 (politieambtenaar en taak). Het verwijderingsbevel zelf volgt uit APV 3:20; de toezichthouders volgen uit APV 6:2 en eventuele aanwijzingsbesluiten. Gekoppeld in `Apv.H3.art3_20_magVerwijderingsbevelGeven`.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:13 lid 4 h en 5:33 lid 3 a → art. 2–3 (politieambtenaar, taak). Volg de bevoegdheid voor de concrete aanwijzing en de aanwijzingen op basis van APV 6:2.

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Zie de hierboven vermelde doelbron.

- [x] 6:2 lid 1 → art. 2–3 en de bepalingen over organisatie, aanstelling en taak voor de kwalificatie ‘functionarissen van de Nationale Politie’. 6:3 → relevante bevoegdheden per politiële taak. Vergelijk de oude verwijzing naar art. 2 Politiewet in de toelichting met de wet op de peildatum.
