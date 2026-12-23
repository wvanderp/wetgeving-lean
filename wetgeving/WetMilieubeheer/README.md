# Wet milieubeheer

- [x] Bronnen: `BWBR0003245_2023-12-06_0.xml` (geldend op 31 december 2023) en `BWBR0003245_2024-01-01_0.xml` (geldend op 9 februari 2024).
- [x] `H01/Inrichting.lean` (tekst 2023): art. 1.1 lid 1, 3 en 4. Koppelpunt `art1_1_lid4_inrichting (b : Bedrijvigheid)`, met de aanwijzing uit het [Besluit omgevingsrecht](../BesluitOmgevingsrecht/README.md); `art1_1_lid4_eenInrichting` voor samenhangende installaties. Gebruikt in `Apv.H4.art4_1_inrichting` (4:1) en `Apv.H4.buitenInrichting` (4:6, 4:6a, 4:13); vervangt nog `historischeWmInrichting` (2:60) en `buitenHistorischeInrichting` (5:34, gekoppeld in `Apv.H5.Art5_34_Situatie.binnenInrichting`).
- [x] `H10/Afvalstoffen.lean` (beide teksten, parameter `Tekst`): afvalstof (art. 1.1), zorgplicht en verboden (art. 10.1), stort- en verbrandingsverbod (art. 10.2), ontheffing (art. 10.63). Koppelpunt `voorziet (t : Tekst) (s : Situatie)`: vervangt `wetMilieubeheer` (5:5, tekst `.december2023`) en `wm`, `wmVoorziet` en `.milieubeheer` (2:29, 2:73a, 2:73b, 5:25, tekst `.februari2024`). Gekoppeld in `Apv.H5` (`Water.lean`).
- [x] Niet gemodelleerd: hoofdstuk 8 (grondslag voor AMvB's, zie het [Activiteitenbesluit](../ActiviteitenbesluitMilieubeheer/README.md)), het inzamelen en vervoeren van bedrijfs- en gevaarlijke afvalstoffen (art. 10.36–10.55) en de afvalstoffenverordening (art. 10.23–10.26). Daar steunt geen APV-regel op.
- Bevinding: de APV noemt bij "inrichting" geen lid. Art. 1.1 lid 1 omvat iedere bedrijfsmatige bedrijvigheid binnen een begrenzing, lid 4 alleen aangewezen categorieën. Een bed and breakfast voor zes personen valt onder lid 1, niet onder lid 4 (`lid1_lid4_verschillen`). Koppelpunt is lid 4, het begrip van het Activiteitenbesluit.
- Bevinding: beide teksten bevatten geen regel over openings- of sluitingstijden, carbid of het innemen van ligplaatsen (gezocht op die woorden). De uitzonderingen in APV 2:29 lid 9, 2:73a, 2:73b en 5:25 werken voor deze wet dus alleen als het om afvalstoffen gaat (`geenAfvalstof_voorzietNiet`). Regels *krachtens* de wet zijn daarbij niet uitputtend nagegaan.
- Bevinding: art. 10.2 lid 1 verbiedt op 9 februari 2024 alleen nog het storten en verbranden van huishoudelijke afvalstoffen; bedrijfsafval valt eronder in de tekst van 2023, niet in die van 2024 (`bedrijfsafval_verbranden`).

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0003245/2024-02-09) · [Historische tekst](https://wetten.overheid.nl/BWBR0003245/2023-12-31)

- [x] APV 2:29 lid 9, 2:73a lid 5 en 2:73b lid 3 → bepaal per situatie toepasselijke Wm-regels op peildatum of overgangsrecht. 2:60 lid 1 → art. 1.1 (inrichting) in de historische tekst van 31 december 2023. Toelichting bij 2:25 en 2:29 → ook vroegere onderliggende milieuregels.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:29 lid 9 → `art2_29_lid9_wmVoorziet`, `art2_29_lid9_geenAfvalstof`.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 4:1, 4:6, 4:6a en 4:13 lid 1 → art. 1.1, ‘inrichting’, tekst op 31 december 2023. Volg de historische afbakening, aangewezen categorieën en samenhang met het Activiteitenbesluit.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Doelbron: [Wet milieubeheer](https://wetten.overheid.nl/BWBR0003245/2023-12-31).

- [x] 5:5 lid 2 → toepasselijke historische afvalregels, incl. art. 1.1 en hoofdstuk 10. 5:34 lid 1 → art. 1.1 inrichting, eveneens op 31 december 2023. 5:25 lid 3 → bepaal de toepasselijke regel volgens de Wm op 9 februari 2024. Toelichting 5:34 → art. 10.2 en 10.63 lid 2, vergelijk de peildata vóór en na inwerkingtreding van de Omgevingswet en volg omgevingsrechtelijke uitvoeringsregels. Gekoppeld in `Apv.H5` (`VuurEnAs.lean`, `Water.lean`, `Parkeren.lean`).
