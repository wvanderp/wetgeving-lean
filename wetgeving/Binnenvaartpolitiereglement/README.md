# Binnenvaartpolitiereglement

[Brondocument](https://wetten.overheid.nl/BWBR0003628/2024-02-09)

Bron: BWB-toestand 2017-01-01_0 (geldend van 1 januari 2017 tot en met 31 december 2024), dus geldend
op de peildatum 9 februari 2024. Alle hoofdstukken en bijlagen zijn uitgewerkt. De tekeningen van de
bijlagen (lichten, seinen, verkeerstekens) zijn als datastructuren gemodelleerd; de patronen van
bijlage 6 volgen de CEVNI-lezing van de afbeeldingen.

- [x] Hoofdstuk 1 `H01/Begrippen.lean`: art. 1.01 onderdelen A–D (schepen, samenstellen, lichten en
  seinen, overige begrippen). `H01/AlgemeneBepalingen.lean`: art. 1.02–1.24 (verantwoordelijkheid,
  goed zeemanschap, minimumleeftijd, bescheiden, meldplichten, bijzondere transporten, evenementen).
- [x] Hoofdstuk 2 `H02/Kentekens.lean`: art. 2.01–2.02 en bijlage 1 (kenletters landen).
- [x] Hoofdstuk 3 `H03/Tekens.lean` (art. 3.01–3.19, bijlagen 2–3) en
  `H03/StilliggendEnBijzonder.lean` (art. 3.20–3.38).
- [x] Hoofdstuk 4 `H04/Geluidsseinen.lean` (art. 4.01–4.04, bijlage 6) en
  `H04/MarifoonRadarAis.lean` (art. 4.05–4.07, bijlage 4).
- [x] Hoofdstuk 5 `H05/Verkeerstekens.lean`: art. 5.01–5.02, bijlage 7 (verkeerstekens) en
  bijlage 8 (betonning).
- [x] Hoofdstuk 6 `H06/Vaarregels.lean` (art. 6.01–6.22) en `H06/KunstwerkenSlechtZicht.lean`
  (art. 6.23–6.33: veerponten, bruggen, stuwen, sluizen, slecht zicht).
- [x] Hoofdstuk 7 `H07/Ligplaats.lean`: art. 7.01–7.11.
- [x] Hoofdstuk 8 `H08/AanvullendeBepalingen.lean`: art. 8.01–8.08 (kleine schepen, snelle
  motorboten, waterskiën, zwemmen).
- [x] Hoofdstuk 9 `H09/Rijksvaarwegen.lean`: art. 9.01–9.08 en bijlagen 9, 10, 13–18, met de
  wateren rond Nissewaard (`NissewaardWater`: Oude Maas, Spui, Hartelkanaal).
- [x] Hoofdstuk 10 `H10/Zeehavens.lean`: art. 10.01–10.11, bijlagen 11 en 12.
- [x] Hoofdstuk 11 `H11/Maas.lean` (vervallen), hoofdstuk 12 `H12/Westerschelde.lean`, hoofdstuk 13
  `H13/DenHelder.lean`.

## Bevindingen

- [ ] Art. 1.01 onder C6 noemt 100–150 flikkeringen per minuut, bijlage 8 100–120
  (`art1_01_C6_bijlage8_verschil`).
- [ ] Art. 1.02 lid 5: dubbele verantwoordelijkheid van schipper en exploitant
  (`art1_02_lid5_dubbel`, `art1_02_lid5_art3_31`).
- [ ] Bijlage 6 verwijst naar niet-bestaande of verkeerde bepalingen (3.46, 6.26 lid 7, 6.33 lid 4)
  (`bijlage6_tekst`).
- [ ] Art. 4.07 lid 2 verwijst naar een volzin die lid 4 als deel van lid 3 leest
  (`art4_07_lid4_deelVanLid3`).
- [ ] Bijlage 7 E.5.3 verwijst naar het verkeerde lid (`bijlage7_E5_3`); bijlage 8 verwijst naar
  ‘bijlage 5’.
- [ ] Art. 6.02 en 6.04 lid 3 zijn tegenstrijdig (`art6_02_6_04_tegenstrijdig`); art. 6.04 kent een
  leemte voor grote spierkrachtschepen (`art6_04_leemte`); art. 6.07 laat gevallen open
  (`art6_07_rechtStuk`); art. 6.11 en teken A.4 voor duwstellen (`art6_11_A4_duwstel`).
- [ ] Art. 7.02 lid 2 heft ook het verbod onder een brug op (`art7_02_lid2_onderBrug`); E.6 heft A.6
  niet op (`art7_03_A6_E6`).
- [ ] Art. 8.01: verouderde ministersnamen.
- [ ] Bijlagen 14–18 spellen dezelfde wateren verschillend (`bijlagen_spelling`); het kitesurfverbod
  van 9.05 geldt alleen op rijkswater (`art9_05_kitesurfenRijkswater`); het Spui valt anders dan de
  Oude Maas onder minder bijlagen (`nissewaard_spui`).
- [ ] Art. 12.07 verwijst naar ‘het vierde lid’ van 6.32, bedoeld is lid 5 (`art12_07_tussenpoos`).

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Doelbron: [Binnenvaartpolitiereglement](https://wetten.overheid.nl/BWBR0003628/2024-02-09).

- [x] 5:24 lid 4 → art. 1.15 (`Apv.H5.art5_24_lid4_bpr`); 5:30 lid 2 → art. 8.08
  (`Apv.H5.art5_30_lid2_bpr`, `Apv.H5.art5_30_wijkt_voor_bpr8_08`).
- [x] **Koppelpunten** met toepassingsgebied ([Vaststellingsbesluit](../VaststellingsbesluitBinnenvaartpolitiereglement/README.md)) in `H07/Voorziening.lean`, elk levert `.binnenvaartpolitiereglement` in `Apv.H5.Waterregeling`:
  5:24 → `art7_01_voorzietVoorwerp`; 5:25 → `art7_02_voorzietLigplaats`; 5:28 → `art1_13_voorzietBeschadiging`; 5:30 → `art8_08_voorziet`.
  De bestaande `Apv.H5.art5_24_lid4_bpr` en `art5_30_lid2_bpr` toetsen het toepassingsgebied nog niet; vervang ze door deze.
- [ ] Interpretatiekeuze 5:28: art. 1.13 verbiedt een schip een verkeersteken te beschadigen en voorziet dus; art. 1.14 legt bij een kunstwerk alleen een meldplicht op, die volgens de toelichting "bovendien nog" naast APV 5:28 geldt (`art1_14_brug`).
- [ ] Interpretatiekeuze 5:25: het BPR voorziet als het de ligplaats verbiedt of met een teken E.5–E.7 toestaat. Bevinding: op de Oude Maas en het Spui verbiedt art. 9.03 elke ligplaats al (`art7_02_spui`), zodat een aanwijzing op grond van APV 5:25 daar niets toevoegt.
- [ ] Vergelijk het begrip schip met de dossierkwalificatie ‘vaartuig’ in 5:24–5:25 en 5:31.
