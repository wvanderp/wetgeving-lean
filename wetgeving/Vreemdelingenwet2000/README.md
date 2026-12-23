# Vreemdelingenwet 2000

Toelichting bij APV 1:8.

[Brondocument](https://wetten.overheid.nl/BWBR0011823/2024-02-09)

- [x] Art. 1 (vreemdeling, gemeenschapsonderdaan), 8 (rechtmatig verblijf, a–m), 9 (document) en 12 (vrije termijn) in `H03/Verblijf.lean`, art. 108 (strafbare feiten) in `H08/Strafbepaling.lean`. Bron: toestand 1 januari 2024, geldend op 9 februari 2024. Of een vergunning terecht is verleend of geweigerd, wordt niet beoordeeld.
- [ ] Invoer: verblijfsrecht op grond van het Unierecht (art. 8 e), uitzettingsbeletsel (art. 64), Associatiebesluit 1/80 en Dublinoverdracht.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0011823/2024-02-09)

- [x] APV 2:28a lid 2 b → `verblijfstitelNodig` en `art9_document`. Bevinding: een EU-burger zonder duurzaam verblijfsrecht heeft geen verblijfstitel (`unieburger_zonderDocument`).
- [x] APV 2:28a lid 2 c en 2:28b lid 2 c → `WetArbeidVreemdelingen.gerechtigdTotArbeid` en `werktInStrijdMetWavOfVw`.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:28a lid 2 b en c → `Art2_28a_Persoon.b`, `Art2_28a_Persoon.c`; 2:28b lid 2 c → `art2_28b_lid2c_illegaleArbeid`.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:6 lid 2 h en lid 3 → `verblijfstitelNodig`; 3:7 lid 1 g en 3:14 lid 1 b → `verblijftInStrijd` en `verblijftOfWerktInStrijd`; 3:7 lid 1 i → `art108_strafbaar`. Gekoppeld in `Apv.H3.art3_6_gegevensVolledig`, `Werkzame.strijdVreemdelingenwet` en `Feit.genoemdInOnderI`.
- [ ] Bevinding: verblijf zonder verblijfsrecht is zelf niet strafbaar (`illegaalVerblijf_nietStrafbaar`) en telt dus niet voor 3:7 lid 1 i.
- [ ] Bevinding: 3:7 lid 1 g en 3:14 lid 1 b noemen alleen deze wet, niet de Wav. De wet kent geen algemeen arbeidsverbod; "werken in strijd met" is gelezen als werken buiten de beperking van de vergunning (invoer per geval).
