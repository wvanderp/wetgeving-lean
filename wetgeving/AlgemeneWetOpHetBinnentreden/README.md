# Algemene wet op het binnentreden

## Lean-model

[H01/Binnentreden.lean](H01/Binnentreden.lean) formaliseert art. 1–8 en 10–12 (BWB-toestand 2010-07-01_0).

- [x] Koppelpunt: `rechtmatigZonderToestemming : Binnentreding → Bool` combineert legitimatie (art. 1), machtiging
  (art. 2–6) en de nachtelijke uren en afwezigheid (art. 7). `Binnentreding.bevoegdheid` is de plek voor de uitkomst van
  APV 6:3 en `Gemeentewet.art149a`.
- [x] `art2_zonderMachtigingOnrechtmatig`: een bevoegdheid uit APV 6:3 alleen is niet genoeg.
- [x] Gekoppeld: `Apv.H6.art6_3_rechtmatig` vult `Binnentreding.bevoegdheid` met APV 6:3.
- Art. 5 leden 2–3 (ruimere machtigingen voor misdrijven, aanhouding en inbeslagneming) zijn niet gemodelleerd; zij
  gelden niet voor toezicht op de APV. Art. 9 (toegang met de sterke arm) en 13 e.v. evenmin.
- Bij bestuursdwang geeft het bestuursorgaan zelf de machtiging: Awb 5:27 lid 2
  ([Awb](../AlgemeneWetBestuursrecht/README.md)).

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0006763/2024-02-09)

- [x] APV Toelichting 2:66 → art. 1–3 en 10 (binnentreden woning, machtiging en verslag).

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Zie de hierboven vermelde doelbron.

- [x] 6:3 → art. 1–4 en 6–11 voor toepasselijke voorwaarden en verslaglegging, samen met Grondwet art. 12 en Gemeentewet art. 149a. Bepaal de beoordeling per bevoegdheid en zaak.
