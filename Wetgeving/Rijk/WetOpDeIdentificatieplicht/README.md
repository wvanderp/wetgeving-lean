# Wet op de identificatieplicht

BWBR0006297, toestand van 2017-03-01, [brontekst](https://wetten.overheid.nl/BWBR0006297/2024-02-09).

## Uitgewerkt

- [H01/Documenten.lean](H01/Documenten.lean) formaliseert art. 1 en 2 (BWB-toestand 2017-03-01_0), met de reisdocumenten van art. 2 [Paspoortwet](https://wetten.overheid.nl/BWBR0005212/2024-02-09).
- Koppelpunt: `art1_identiteitsbewijs : Document → Bool` ("geldig identiteitsbewijs als bedoeld in artikel 1").
- Open: welk document een vreemdeling "ingevolge de Vreemdelingenwet 2000" moet hebben (onder 2°) is een feit in `Document.vreemdelingendocument`. Dat volgt uit de [Vreemdelingenwet 2000](../Vreemdelingenwet2000/README.md) en het [Vreemdelingenbesluit 2000](../Vreemdelingenbesluit2000/README.md). Een ministeriële aanwijzing op grond van lid 2 is niet nagezocht en is ook een feit.

## Interpretatiekeuzes

- de slotvoorwaarden van art. 1 lid 1 onder 4° (geen maatregel, geen ontzegging, pasfoto) zijn op alle rijbewijzen toegepast. De woonplaatseis geldt alleen voor het buitenlandse rijbewijs.
