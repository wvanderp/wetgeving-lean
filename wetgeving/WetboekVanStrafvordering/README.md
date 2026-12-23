# Wetboek van Strafvordering

## Lean-model

BWB-toestand 2024-01-01_0.

- [x] [Boek1/Opsporingsambtenaren.lean](Boek1/Opsporingsambtenaren.lean): art. 141 en 142.
  `art141_opsporingsambtenaar` en `art142_opsporingsbevoegd` (alleen de titel; akte, eed en gebied staan in het
  [Besluit buitengewoon opsporingsambtenaar](../BesluitBuitengewoonOpsporingsambtenaar/README.md)).
- [x] [Boek2/Strafbeschikking.lean](Boek2/Strafbeschikking.lean): art. 257a, 257e en 257f.
  `Strafbeschikking.onherroepelijkVanaf`/`onherroepelijkOp`. Stelling `art257a_geenVrijheidsstraf`.
- [x] [Boek3/Rechtsmiddelen.lean](Boek3/Rechtsmiddelen.lean): termijnen van art. 408 en 432,
  `Einduitspraak.onherroepelijkVanaf`/`onherroepelijkOp`.
- [x] [Boek4/ToegangHandelaar.lean](Boek4/ToegangHandelaar.lean): art. 552, `art552_toegang`.
- [x] [Boek6/Tenuitvoerlegging.lean](Boek6/Tenuitvoerlegging.lean): art. 6:1:16, 6:1:17 en 6:6:21,
  `Art6_6_21_Bevel.geldtAlsVrijheidsstraf` (APV 3:7 lid 2 a).
- [ ] Koppelen (fase 2): APV 3:7 lid 1 h–i in `ApvNissewaard/H3/Vergunning.lean` → `Veroordeling.onherroepelijk`
  afleiden met `Einduitspraak.onherroepelijkOp` of `Strafbeschikking.onherroepelijkOp`.
- [x] Gekoppeld: APV 6:2 en 6:3 in `ApvNissewaard/H6/Slotbepalingen.lean` (`Persoon.functie`,
  `Persoon.belastMetOpsporing` met `art141_opsporingsambtenaar`).
- Bevinding: een strafbeschikking kent geen vrijheidsstraf. Zij kan daarom APV 3:7 lid 1 onder h niet vervullen,
  onder i wel.
- Interpretatie: de wet omschrijft "onherroepelijk" niet. Het model leidt het begrip af uit art. 6:1:16 lid 1 en
  257e/257f: er staat geen gewoon rechtsmiddel meer open en er loopt er geen.
- Art. 160–161 (aangifte) staan alleen in de toelichting bij APV 2:66–2:68 en zijn niet gemodelleerd.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0001903/2024-02-09)

- [x] APV Toelichting 2:43 → opsporingscontext; 2:66–2:68 → art. 141–142, 160–161 en 552 (opsporing, aangifte, binnentreden).

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:7 lid 1 h–i en lid 2 a → art. 257a e.v. (strafbeschikking), toepasselijke regels voor onherroepelijkheid en boek 6 voor het bevel tot tenuitvoerlegging. Volg ook de fiscale strafbeschikking via art. 76 AWR.

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Zie de hierboven vermelde doelbron.

- [x] 6:2–6:3 → art. 141–142 (opsporingsambtenaren en taakbereik), toepasselijke regels voor opsporing in woningen en art. 552 voor de bijzondere helingscontext genoemd in de toelichting. Volg Besluit buitengewoon opsporingsambtenaar en afzonderlijke aanwijzingen per persoon of functie.
