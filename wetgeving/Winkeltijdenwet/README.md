# Winkeltijdenwet

Art. 1–3 en 9 zijn nodig voor de [Verordening Winkeltijden Nissewaard 2021](../WinkeltijdenNissewaard/README.md).

[Brondocument](https://wetten.overheid.nl/BWBR0007952/2024-02-09)

- [x] Art. 1 (winkel, goederen, particulier), art. 2 (verboden), art. 3 (vrijstelling door de raad, ontheffing door het college) en art. 9 (grens voor verordeningen) in `H01/Verboden.lean`, bron toestand 1 januari 2022 (`BWBR0007952_2022-01-01_0.xml`), geldend op 9 februari 2024. `art2_lid2_zelfdeTijden`: lid 2 geldt op precies de momenten van lid 1.
- [ ] Bevinding: "werkdagen" (art. 2 lid 1 onder c, art. 9) is niet gedefinieerd. Gelezen als "geen zondag" botst art. 9 met art. 2 lid 1 onder b: Hemelvaartsdag 10.00 uur is dan een werkdag tussen 6 en 22 uur, waarover een verordening volgens art. 9 niets mag regelen, terwijl het verbod van onder b daar geldt (`art9_botstMet_lid1b`). Gekozen: de doelgerichte lezing `art9_grens` (art. 9 beschermt alleen tijden waarop art. 2 de winkel openlaat).
- [x] Art. 6 (ontheffing wegens een andere rustdag) en de koppelpunten voor het winkelbegrip in `H01/Winkel.lean`. Art. 8 staat in het [Vrijstellingenbesluit](../VrijstellingenbesluitWinkeltijdenwet/README.md).
- [x] `H01/Kalender.lean`: `Tijdstip.op` leidt zondag en feestdagen af uit de kalenderdag.
- [ ] Art. 10 (nietigheid van eenzijdige wijziging van openingstijden) is niet uitgewerkt; geen APV-norm gebruikt het.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0007952/2024-02-09)

- [x] APV 2:28 lid 2 a → `nevenactiviteitInWinkel`.
- [x] APV 2:29 lid 7 → `WinkeltijdenNissewaard.winkelGesloten`.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:28 lid 2 a → `art2_28_lid2_vrijgesteld`; 2:29 lid 7 → `Art2_28_Locatie.winkelVan`.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [ ] APV Toelichting 3:12 → alleen toelichting, geen norm. Een sekswinkel is een gewone winkel: gebruik `WinkeltijdenNissewaard.winkelGesloten`.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:14 lid 2 a → `bezorgingVanuitWinkel`; 5:23 lid 2 → `voortdurendWinkelruimte`. Bevinding: bezorging door een webwinkel zonder toegankelijke winkelruimte valt niet onder de uitzondering (`webwinkel_geenUitzondering`). Gekoppeld in `Apv.H5` (`Verkoopactiviteit.winkelbezorging`, `art5_23_lid2_uitgezonderd`).
