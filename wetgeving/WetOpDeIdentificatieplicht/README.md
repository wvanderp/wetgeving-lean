# Wet op de identificatieplicht

## Lean-model

[H01/Documenten.lean](H01/Documenten.lean) formaliseert art. 1 en 2 (BWB-toestand 2017-03-01_0), met de
reisdocumenten van art. 2 [Paspoortwet](https://wetten.overheid.nl/BWBR0005212/2024-02-09).

- [x] Koppelpunt: `art1_identiteitsbewijs : Document → Bool` ("geldig identiteitsbewijs als bedoeld in artikel 1").
- [x] Gekoppeld: APV 3:6 lid 2 g en lid 3 (`Apv.H3.art3_6_lid2_voldoet`).
- [ ] Koppelen (fase 2): APV 2:28a lid 2 a → vervang de vlag voor het identiteitsbewijs door een
  `Document` met `art1_identiteitsbewijs`.
- Interpretatie: de slotvoorwaarden van art. 1 lid 1 onder 4° (geen maatregel, geen ontzegging, pasfoto) zijn op alle
  rijbewijzen toegepast. De woonplaatseis geldt alleen voor het buitenlandse rijbewijs.
- Open: welk document een vreemdeling "ingevolge de Vreemdelingenwet 2000" moet hebben (onder 2°) is een feit in
  `Document.vreemdelingendocument`. Dat volgt uit de [Vreemdelingenwet 2000](../Vreemdelingenwet2000/README.md) en het
  [Vreemdelingenbesluit 2000](../Vreemdelingenbesluit2000/README.md). Een ministeriële aanwijzing op grond van lid 2 is
  niet nagezocht en is ook een feit.
- 5:13 lid 4 b: de APV vraagt alleen dat de collectant zich kan legitimeren en noemt deze wet niet. Art. 1 is daar geen
  afhankelijkheid van de norm.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0006297/2024-02-09)

- [x] APV 2:28a lid 2 a → art. 1, geldige identiteitsdocumenten voor exploitant en leidinggevenden.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:28a lid 2 a → `Art2_28a_Persoon.a`.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:6 lid 2 g en lid 3 → art. 1 (geldig identiteitsbewijs voor exploitant en beheerder).

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:13 lid 4 b → art. 1 als mogelijke invulling van kunnen legitimeren; licht de bewijsmaatstaf voor collectanten toe. 5:13 lid 4 h → volg Politiewet 2012 en de bevoegdheid van de ambtenaar.
