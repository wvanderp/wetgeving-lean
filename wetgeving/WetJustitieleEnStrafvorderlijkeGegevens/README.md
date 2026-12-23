# Wet justitiële en strafvorderlijke gegevens

[H02/VerklaringOmtrentGedrag.lean](H02/VerklaringOmtrentGedrag.lean) formaliseert art. 28–30 en 35 (BWB-toestand
2023-11-01_0).

- [x] Koppelpunt: `vogOpgesteldBinnen 3 verklaring aanvraag`, met `art28_vog`.
- [x] Koppelen (fase 2): APV 2:28a lid 2 h in `ApvNissewaard/H2/OpenbareInrichtingen.lean` → `vogDatums` vervangen door
  een lijst `Verklaring`.
- Art. 39f (verstrekking aan de burgemeester) staat alleen in de toelichting bij 2:25 en is geen afhankelijkheid van een
  norm. Het is niet gemodelleerd.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0014194/2024-02-09)

- [x] APV 2:28a lid 2 h → art. 28 e.v., verklaring omtrent het gedrag; de termijn van drie maanden komt uit de APV.
- [x] Toelichting 2:25 → art. 39f lid 1 b en d en lid 2 a, verstrekking van
  strafvorderlijke gegevens aan de burgemeester.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:28a lid 2 h → `Art2_28a_Persoon.h`.
