# Hof Den Haag 23 december 2026, consulaire bijstand Gaza

[Bericht van het gerechtshof](https://www.rechtspraak.nl/organisatie-en-contact/organisatie/gerechtshoven/gerechtshof-den-haag/nieuws/2026/12/de-staat-moet-consulaire-bijstand-verlenen-aan-6-jarige-jongetje-uit-gaza-voor-medische-behandeling-in-nederland),
hoger beroep tegen [het vonnis van 27 november 2026](../../RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md)

Het hof gebiedt de Staat zich in te spannen voor de uitreis van een jongen van zes (eiser sub 138) die een dringende
operatie nodig heeft, en van zijn gezin. Over de andere eisers beslist het hof op 19 januari 2027.

> **Voorlopig.** Het hof deed mondeling uitspraak; alleen het bericht is gepubliceerd. De uitwerking moet er uiterlijk op
> 6 januari 2027 zijn (`uitwerking_uiterlijk`). Er is nog geen ECLI-nummer.

## Uitkomst

**De motivering in het bericht is onvolledig** (`gebod_onvolledig`). Dat betekent niet dat de uitspraak onjuist is. Het
hof zegt dat het belang van het kind zwaarder weegt, maar het bericht zegt niet waarom de rechter die afweging mag maken.
Volgens de rechtbank mocht dat niet. Binnen dit kader sluit elk van deze stappen het gat (`ontbrekendeStap`):

| Stap | Inhoud | Bewijs |
|---|---|---|
| A | De Staat heeft voor dit kind een bijzondere verantwoordelijkheid en zijn recht op leven is in geding | `stapA_draagt` |
| B | De weigering wordt rechtstreeks getoetst aan art. 3:1 lid 2 en 3:4 Awb | `stapB_draagt` |
| C | Er is een wettelijke aanspraak op bijstand; rechtbank en Raad van State vonden die niet | `stapC_draagt` |

Zeker is dat het hof op een rechtspunt van de rechtbank afwijkt (`afwijkingVanVonnis`): met haar rechtsopvatting volgt
het gebod nooit, hoe zwaar het belang ook weegt.

## Ook bewezen

- `Procedure.lean`: het hoger beroep was op tijd, het hof was bevoegd en mocht mondeling uitspraak doen. De mvv kan
  alleen in persoon worden afgegeven, zonder mogelijkheid van ontheffing. Cassatie kan tot en met 17 februari 2027.
- Zonder rechtsmacht kan het gebod niet rechtstreeks op het EVRM of het IVRK steunen (`nietRechtstreeksOpVerdrag`).
- De uitkomst voor de andere eisers ligt open (`anderen_open`).

## Nog te doen

- Werk na publicatie `vaststellingen` in `Beslissing.lean` bij, met de rechtsoverwegingen en het ECLI-nummer.
- De ouders en het zusje: het gebod geldt ook voor hen, maar het bericht motiveert alleen het belang van de jongen. Het
  model toetst alleen zijn vordering.
- Dat rechtsmacht ontbreekt, is overgenomen uit rov. 5.9 van het vonnis. Oordeelt het hof anders, dan is er een vierde
  rechtsgrond (`gebod_iff`).
