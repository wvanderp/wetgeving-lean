# Alcoholwet (voorheen Drank- en Horecawet)

Toelichting bij APV 1:5.

[Brondocument](https://wetten.overheid.nl/BWBR0002458/2024-02-09)

- [x] Bron: toestand 1 januari 2024 (`BWBR0002458_2024-01-01_0.xml`), geldend op 9 februari 2024. `H01/Begrippen.lean`: art. 1 (alle begrippen die de APV gebruikt). `H01/Vergunning.lean`: art. 3, 4 lid 1–4, 8 lid 1 en 35.
- [ ] Art. 3 als voorbeeld van een persoonsgebonden vergunning staat alleen in de toelichting (1:5) en is overgeslagen.
- [ ] De eisen krachtens art. 8 lid 2 (Alcoholbesluit) en lid 3 (sociale hygiëne) raken geen APV-norm en zijn niet uitgewerkt.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0002458/2024-02-09)

- [x] 2:34a: `art1_alcoholhoudend`, `art1_horecabedrijf`, `art1_horecalokaliteit`, `art1_inrichting`, `art1_paracommercieel`, `art1_sterkeDrank`, `art1_slijtersbedrijf`, `art1_zwakAlcoholhoudend` vervangen de parameter `alcoholwet` van `Apv.H2.art2_34a_betekenis`. 2:34b: `paracommercieelSportief`; `art4_lid3_apv2_34b` toetst dat de verordening de verplichte onderwerpen regelt; `art4_lid4_kanOntheffen` is een ontheffing die de APV niet noemt. 2:34c en 2:38a lid 1 c: `art3_vergunningplichtig` en `art3_lid1_overtreding`. 2:48 lid 2: `terrasBijHorecabedrijf` (a) en `art35_geldt` (b), voor `horecaTerras` en `anderePlaatsMetOntheffing35`. APV 2:34a–2:34c → art. 1, 3 en 4 (acht begrippen, vergunning en paracommercie). 2:38a lid 1 c → vergunningplicht art. 3. 2:48 lid 2 → art. 1 en 35, in de APV met de oude naam Drank- en Horecawet. Toelichting afdeling 4 → ook art. 8 en eisen aan leidinggevenden.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] Voor APV 3:7 lid 1 i is alleen nodig dat een uitspraak een overtreding van deze wet betreft; dat is een feit uit het vonnis. Het verbod van art. 3 staat in `art3_lid1_overtreding`. APV 3:7 lid 1 i → de overtreden bepalingen bij of krachtens de Alcoholwet per uitspraak of strafbeschikking. Toelichting 3:2 → historisch art. 1 lid 1, definitie ‘leidinggevende’ onder 1°, in de Drank- en Horecawet van vóór 1 juli 2021.

## Bevindingen

- [ ] APV 2:48 noemt de Drank- en Horecawet; de wet heet in de geldende tekst Alcoholwet. Gelezen als dezelfde wet.
- [ ] Een openbare inrichting zonder alcohol is geen horecabedrijf in de zin van art. 1 (`art1_horecabedrijf_vereistAlcohol`). De uitzondering van APV 2:48 lid 2 a helpt dus alleen terrassen waar ook alcohol wordt geschonken.
- [ ] APV 2:28d vraagt een leeftijd van 18 jaar, art. 8 lid 1 a vraagt 21 jaar voor leidinggevenden van een horecabedrijf. Beide gelden naast elkaar.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:34a → `art2_34a_betekenis`; 2:34b → `art2_34b_soort`, `art2_34b_lid1_4_overtreding` en `Art2_34b_Ontheffing.geldtOp`; 2:34c → `art2_34c_kanBeperken`.
- [ ] Art. 35 lid 1: "ten hoogste twaalf dagen" is gelezen als twaalf kalenderdagen, begin- en einddag meegeteld.
