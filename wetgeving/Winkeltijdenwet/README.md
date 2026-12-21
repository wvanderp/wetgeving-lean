# Winkeltijdenwet

Art. 1–3 en 9 zijn nodig voor de [Verordening Winkeltijden Nissewaard 2021](../WinkeltijdenNissewaard/README.md).

[Brondocument](https://wetten.overheid.nl/BWBR0007952/2024-02-09)

- [x] Art. 1 (winkel, goederen, particulier), art. 2 (verboden), art. 3 (vrijstelling door de raad, ontheffing door het college) en art. 9 (grens voor verordeningen) in `H01/Verboden.lean`, bron toestand 1 januari 2022 (`BWBR0007952_2022-01-01_0.xml`), geldend op 9 februari 2024. `art2_lid2_zelfdeTijden`: lid 2 geldt op precies de momenten van lid 1.
- [ ] Bevinding: "werkdagen" (art. 2 lid 1 onder c, art. 9) is niet gedefinieerd. Gelezen als "geen zondag" botst art. 9 met art. 2 lid 1 onder b: Hemelvaartsdag 10.00 uur is dan een werkdag tussen 6 en 22 uur, waarover een verordening volgens art. 9 niets mag regelen, terwijl het verbod van onder b daar geldt (`art9_botstMet_lid1b`). Gekozen: de doelgerichte lezing `art9_grens` (art. 9 beschermt alleen tijden waarop art. 2 de winkel openlaat).
- [ ] Art. 6 (rustdag op een andere dag dan zondag), art. 8 (vrijstelling bij AMvB) en art. 10 (nietigheid van eenzijdige wijziging van openingstijden) zijn niet uitgewerkt; art. 6 en 8 zijn invoer via `anders` in `WinkeltijdenNissewaard.art3_overtreding`.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0007952/2024-02-09)

- [ ] APV 2:28 lid 2 a → winkelbegrip in art. 1 (`art1_winkel` staat in Lean; koppel 2:28 lid 2 a). 2:29 lid 7 en toelichting bij afdeling 4 → art. 2–3 (sluiting en gemeentelijke afwijkingen).

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [ ] APV Toelichting 3:12 → art. 1–3 (winkelbegrip, sluiting en plaatselijke afwijkingen) voor sekswinkels. Volg de plaatselijke winkeltijdenregeling.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [ ] 5:14 lid 2 a en 5:23 lid 2 → art. 1 (winkel). Onderzoek de concrete exploitatie bij huisbezorging en voortdurend winkelgebruik. Volg lokale winkeltijdenregels alleen waar openingstijden voor het dossier relevant zijn.
