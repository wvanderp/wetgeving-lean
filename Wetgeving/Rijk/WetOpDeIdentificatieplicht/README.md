# Wet op de identificatieplicht

BWBR0006297, toestand van 2026-10-01, [brontekst](https://wetten.overheid.nl/BWBR0006297/2026-10-01).

## Uitgewerkt

- [H01/Documenten.lean](H01/Documenten.lean) formaliseert art. 1 en 2, met de reisdocumenten van art. 2 [Paspoortwet](../Paspoortwet/README.md) en de identiteitskaart van art. 2 lid 1
  [Wet op de Nederlandse identiteitskaart](../WetOpDeNederlandseIdentiteitskaart/README.md).
- Koppelpunt: `art1_identiteitsbewijs : Document → Bool` ("geldig identiteitsbewijs als bedoeld in artikel 1").
- [Samenhang/Vreemdelingen.lean](Samenhang/Vreemdelingen.lean): welk document een vreemdeling moet hebben (onder 2°), volgt uit art. 4.21 [Vreemdelingenbesluit 2000](../Vreemdelingenbesluit2000/README.md).

## Wijziging per 1 oktober 2026

De Nederlandse identiteitskaart is uit de Paspoortwet gehaald en heeft een eigen wet (Stb. 2026, 180). Art. 1 lid 1 onder 1° verwijst nu daarnaar. Welke documenten tellen, is niet veranderd. De regelingen die
`art1_identiteitsbewijs` gebruiken, hoefden daarom niet te worden aangepast.

## Interpretatiekeuzes

- De slotvoorwaarden van art. 1 lid 1 onder 4° (geen maatregel, geen ontzegging, pasfoto) zijn op alle rijbewijzen toegepast. De woonplaatseis geldt alleen voor het buitenlandse rijbewijs.
- "Geldig" is ook bij de identiteitskaart gelezen, al staat het er niet bij (`art1_identiteitskaart_letter`).
- Een identiteitskaart van vóór 1 oktober 2026 telt mee. Een bepaling die dat zegt, is niet gevonden.

## Niet uitgewerkt

- Een ministeriële aanwijzing op grond van lid 2 is niet nagezocht en is een feit.
