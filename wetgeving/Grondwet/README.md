# Grondwet

Wom art. 1 lid 2 via APV 1:1. De toelichting bij handelsreclame noemt ook art. 7 leden 1 en 4.

[Brondocument](https://wetten.overheid.nl/BWBR0001840/2024-02-09)

- [x] Art. 6 lid 2 (gebouwen en besloten plaatsen) is uitgewerkt in `H01/Grondrechten.lean`. [Wom](../WetOpenbareManifestaties/README.md) art. 1 gebruikt `art6_lid2_gebouwOfBeslotenPlaats`; Wom art. 2 is gekoppeld aan de doelen van art. 6 lid 2 en 9 lid 2 (`art2_conform_grondwet`).
- [x] Art. 7 is uitgewerkt, met lid 4 (handelsreclame) en het verbod op voorafgaand verlof of toezicht per middel. APV 1:1 ‘handelsreclame’ is gekoppeld via `Aanprijzing.alsUiting`.
- [ ] Werk de rechtspraak over het verspreidingsrecht (art. 7 lid 1, Tilburgse APV-arrest) verder uit dan de open norm "maakt het middel geheel onmogelijk", en bepaal welke APV-verboden (2:42, 5:15, 5:17) verspreidingsregels zijn.
- [ ] Toets of APV-begrip handelsreclame en het grondwettelijke begrip echt samenvallen (nu een interpretatiekeuze in APV 1:1).

Nagelopen voor de APV-normen: 2:42 lid 7, 3:22 lid 2, 5:15 lid 3 b en 6:3 hebben een koppelpunt (`art7_lid1_drukpers` voor 5:15). De overige open punten zijn rechtspraak of verwijzingen uit de toelichting; daarvan hangt geen uitkomst van een norm af. Koppelen (fase 2): 5:15 lid 3 b.

## Lean-modules

`H01/Grondrechten.lean`, bron BWBR0001840 toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op 9 februari 2024. Bevat art. 6, 7, 8, 9, 11 en 12 en de gedeelde begrippen `Grondslag` ("bij de wet" tegenover "bij of krachtens de wet"), `Beperkingsdoel` en `Regel`. Wat een besloten plaats, handelsreclame of woning is, blijft invoer.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0001840/2024-02-09)

- [x] APV 2:42 lid 7 → art. 7: `art2_42_lid7_grondwet7` bewijst dat een inhoudsneutrale nadere regel niet onder het verlofverbod van art. 7 leden 2–3 valt.
- [ ] APV Toelichting 2:3, 2:6, 2:9, 2:10, 2:24 en 2:42 → art. 6–9, godsdienst, meningsuiting, vereniging, vergadering en betoging. Art. 6, 8 en 9 staan in Lean; koppel de APV-artikelen 2:3, 2:6, 2:9, 2:10 en 2:24 nog aan art. 7 en 9.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:22 lid 2 → art. 7 lid 1 (openbaren van gedachten en gevoelens): `art3_22_overtreding` gebruikt `art7_lid1_drukpers`.
- [x] Via APV 1:1 en art. 1 lid 2 Wom gebruikt ‘openbare plaats’ in 3:18, 3:19 en 3:21 art. 6 lid 2.
- [ ] Toelichting 3:15 lid 2 h → art. 11 (lichamelijke integriteit). `art11_beperkingToegestaan` bestaat; koppel 3:15 eraan.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] 4:8 via APV 1:1 en art. 1 lid 2 Wom → art. 6 lid 2.
- [ ] APV Toelichting 4:15 → art. 7 leden 1 en 4 (handelsreclame en drukpers). `art1_1_handelsreclame_grondwet7_lid4` is er; koppel 4:15 zelf.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:14, 5:17 en 5:36 lid 1 a → art. 6 lid 2 via Wom en APV 1:1.
- [ ] 5:15 lid 3 b en toelichting 5:13–5:15 → art. 7 lid 1, verspreiden en colporteren. Toelichting 5:7 → art. 7 lid 4 (handelsreclame).

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Zie de hierboven vermelde doelbron.

- [x] 6:3 → art. 12 (huisrecht): grondslag (lid 1), legitimatie en mededeling van het doel (lid 2) en verslag (lid 3) staan in Lean. `art6_3_grondwet12_lid1`, `art6_3_grondwet12` en `art6_3_zonderLegitimatie` koppelen APV 6:3.
- [ ] Koppel 6:3 aan art. 149a Gemeentewet en de Awbi (de wettelijke uitzonderingen van art. 12 lid 2 en de regels voor uitstel van het verslag). Volg waar relevant de doorwerking van art. 8 EVRM.
