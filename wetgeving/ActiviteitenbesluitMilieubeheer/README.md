# Activiteitenbesluit milieubeheer

- [x] Bron: toestand 1 juli 2023 (`BWBR0022762_2023-07-01_0.xml`), geldend op 31 december 2023.
- [x] `H01/Begrippen.lean`: inrichting type A, B en C (art. 1.2), gevoelige gebouwen en terreinen (art. 1.1, 1.3c), zorgplicht voor lichthinder (art. 2.1, 2.1a). Koppelpunten: `art1_2_type` in `Apv.H4.art4_1_afd1VanToepassing` (4:1); `art1_1_gevoeligGebouw` en `art1_1_gevoeligTerrein` in `Apv.H4.art4_5_lid1_meetpunt` (4:5) en `art4_2_lid6_meetpunt` (4:2); `reclame_voorziet` in `Apv.H4.art4_15_overtreding` (4:15).
- [x] `H02/Geluid.lean`: art. 2.16b, 2.17 (tabellen 2.17a en 2.17c–g), 2.17a, 2.18 lid 1 en 5, 2.19a, 2.20, 2.21. Koppelpunt `geldendeNorm (s : Geluidsituatie)`: de grenswaarde achter `Apv.H4.Regime.activiteitenbesluit`.
- [x] `H03/Sportverlichting.lean`: art. 3.147 en 3.148. Koppelpunt `art3_148_overtreding` voor APV 4:2 lid 2 en 4:3 lid 2.
- [x] Niet gemodelleerd: de verordening voor agrarische gebieden (art. 2.17 lid 7–9), de meetregels van art. 2.18 lid 2–4 en 6–10, art. 2.22 en de overige activiteiten van hoofdstuk 3 en 4. De lijst van type A onder i (1°–16°) is uitgewerkt in `ActiviteitH3H4`; een andere activiteit uit hoofdstuk 3 of 4 is `.andere` met haar artikel. De vergunningplicht (type C) komt uit het [Besluit omgevingsrecht](../BesluitOmgevingsrecht/README.md).
- [x] Art. 2.19, dat APV 4:2 en 4:3 noemen, staat niet in de geldende tekst: art. 2.19a lid 1 geldt "tot de inwerkingtreding van artikel 2.19".
- Bevinding: art. 2.21 lid 1 stelt alleen vrij "voor zover de naleving van deze normen redelijkerwijs niet kan worden gevergd". APV 4:2 lid 1 en 4:3 lid 1 stellen zonder die voorwaarde vrij (`naleving_te_vergen_geenVrijstelling`). Het maximum van tien dagen in APV 4:3 blijft binnen de twaalf van het besluit.
- Bevinding: art. 3.148 geldt ook voor inrichtingen type C (art. 3), maar APV 4:2 en 4:3 alleen voor type A en B (APV 4:1). Een sportcomplex type C krijgt dus geen vrijstelling voor de verlichting (`typeC_verlichting`).
- Bevinding: het besluit noemt "reclame" niet. APV 4:15 lid 2 werkt daarom alleen via de zorgplicht tegen lichthinder van een inrichting; bij verkeersgevaar door een onverlicht bord blijft het APV-verbod gelden (`reclame_zonderLicht_ofInrichting`).
- [x] Art. 4.113, dat de APV-toelichting noemt, is in deze tekst leeg; de regel over sportverlichting is art. 3.148.
- [x] Interpretatie: tabel 2.17c noemt alleen gevoelige gebouwen *op* het bedrijventerrein. Voor een gebouw daarbuiten is het regime `.algemeen` bedoeld; de tekst zegt dat niet uitdrukkelijk.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0022762/2023-12-31)

- [x] APV Toelichting 2:29 → geluidvoorschriften en werkingssfeer voor horeca en terrassen, onder meer art. 2.17–2.21. Historische tekst van 31 december 2023.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 4:1 → art. 1.1 en afdeling 2.8 (type A/B/C, gevoelige gebouwen en terreinen). 4:2 leden 1–2 en 4:3 leden 1–2 → art. 2.17, 2.17a, 2.19, 2.19a, 2.20, 2.21 en 3.148. 4:5 lid 1 → art. 2.18 lid 1 f en lid 5 (onversterkte muziek). 4:15 lid 2 → toepasselijke bepaling over reclame, licht of hinder. Gebruik de tekst van 31 december 2023. De toelichting bij 4:2 en 4:3 gebruikt ook het vroegere nummer 4.113; vergelijk met art. 3.148 en volg het omgevingsrechtelijke overgangsrecht.
