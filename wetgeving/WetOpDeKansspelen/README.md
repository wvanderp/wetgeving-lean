# Wet op de kansspelen

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0002469/2024-02-09)

- [x] Bron: toestand 1 oktober 2022 (`BWBR0002469_2022-10-01_0.xml`), geldend op 9 februari 2024. `Titel1/Kansspel.lean` (art. 1, 2, 27g) en `Titel5a/Speelautomaten.lean` (art. 30, 30b, 30c, 30h).
- [x] Koppelpunten: `art1_kansspel` (2:24 lid 1 d); `speelgelegenheid_voorziet` voor `wokVoorziet` in `Apv.H2.art2_39_verboden`; `art30_d_hoogdrempelig`, `art30_e_laagdrempelig` en `art30c_lid2_aantal` (2:40, met bewijs `art30c_volgtApv2_40`); `art30_c_kansspelautomaat` (2:38a afdeling 7).
- [ ] Bevinding: de wet definieert "kansspel" niet als los begrip. APV 2:24 lid 1 d is gelezen als de gelegenheid van art. 1 lid 1 a.
- [ ] Bevinding: APV 2:39 heeft door lid 2 alleen nog betekenis voor spelen waarin deelnemers overwegende invloed hebben en die geen speelautomaat zijn (`behendigheidsspel_nietVoorzien`).
- [ ] Bevinding: APV 2:40 zegt niets over een inrichting zonder rechtmatig horecabedrijf met alcohol; die is hoog- noch laagdrempelig (`art30_geenVanBeide`). Daar geldt het verbod van art. 30b.
- [ ] De aanwijzing van laagdrempelige inrichtingen bij AMvB (art. 30c lid 3) en de afzonderlijke kansspelvergunningen (titels Ia–IVa, Vb) zijn niet uitgewerkt: APV 2:39 vraagt alleen of de wet voorziet.
- [x] APV 2:24 lid 1 d → art. 1 en bijzondere kansspelregimes. 2:38a lid 2 (afdeling 7), 2:39 lid 2 en 2:40 → art. 30 (kansspelautomaat, hoog- en laagdrempelige inrichting), 30b–30c (aanwezigheidsvergunning en aantallen).
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:38a lid 2 (afdeling 7) → `art2_38a_2_lid2_betekenis`; 2:39 lid 2 → `art2_39_verboden`; 2:40 → `art2_40_toegestaan` (`art2_40_volgt_art30c`).
