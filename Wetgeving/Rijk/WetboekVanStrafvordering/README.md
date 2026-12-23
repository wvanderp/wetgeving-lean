# Wetboek van Strafvordering

BWBR0001903, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0001903/2024-02-09).

## Uitgewerkt

- BWB-toestand 2024-01-01_0.
- [Boek1/Opsporingsambtenaren.lean](Boek1/Opsporingsambtenaren.lean): art. 141 en 142. `art141_opsporingsambtenaar` en `art142_opsporingsbevoegd` (alleen de titel; akte, eed en gebied staan in het [Besluit buitengewoon opsporingsambtenaar](../BesluitBuitengewoonOpsporingsambtenaar/README.md)).
- [Boek1/Raadsman.lean](Boek1/Raadsman.lean): art. 28 lid 1, 37, 38 lid 1–3, 43 lid 2–3 en 44, alleen voor art. 5 lid 2 [Wet tijdelijk huisverbod](../WetTijdelijkHuisverbod/README.md).
- [Boek1/VoorlopigeHechtenis.lean](Boek1/VoorlopigeHechtenis.lean): art. 67 lid 1, voor art. 3.3 lid 2 [Alcoholbesluit](../Alcoholbesluit/README.md).
- [Boek2/Strafbeschikking.lean](Boek2/Strafbeschikking.lean): art. 257a, 257e en 257f. `Strafbeschikking.onherroepelijkVanaf`/`onherroepelijkOp`. Stelling `art257a_geenVrijheidsstraf`.
- [Boek3/Rechtsmiddelen.lean](Boek3/Rechtsmiddelen.lean): termijnen van art. 408 en 432, `Einduitspraak.onherroepelijkVanaf`/`onherroepelijkOp`.
- [Boek4/ToegangHandelaar.lean](Boek4/ToegangHandelaar.lean): art. 552, `art552_toegang`.
- [Boek6/Tenuitvoerlegging.lean](Boek6/Tenuitvoerlegging.lean): art. 6:1:16, 6:1:17 en 6:6:21, `Art6_6_21_Bevel.geldtAlsVrijheidsstraf`.
- Art. 160–161 (aangifte) zijn niet uitgewerkt.

## Interpretatiekeuzes

- Art. 67 lid 1 onder b bevat in de geconsolideerde tekst "350d351" zonder scheiding. Het model leest art. 350d en 351.
- de wet omschrijft "onherroepelijk" niet. Het model leidt het begrip af uit art. 6:1:16 lid 1 en 257e/257f: er staat geen gewoon rechtsmiddel meer open en er loopt er geen.
