# Wet openbare manifestaties

APV 1:1, ‘openbare plaats’.

[Brondocument](https://wetten.overheid.nl/BWBR0004318/2024-02-09)

- [x] Art. 1 levert de definitie van openbare plaats voor APV 1:1.
- [x] Art. 1 lid 2 gebruikt [art. 6 lid 2 Grondwet](../Grondwet/README.md) (`Grondwet.art6_lid2_gebouwOfBeslotenPlaats`). Of een plaats een gebouw of besloten plaats is, blijft invoer.
- [x] Art. 2 is gekoppeld aan de doelen van art. 6 lid 2 en 9 lid 2 Grondwet (`art2_conform_grondwet`); `Manifestatie.grondrecht` geeft het grondrecht per categorie.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0004318/2024-02-09)

- [x] APV 2:3 lid 1 gebruikt de Wom voor betogingen en samenkomsten, inclusief de eenmalige kennisgeving van een reeks onder art. 3 lid 2. De bestaande APV-functies bepalen de termijn en de vereiste gegevens.
- [x] De Lean-modules modelleren de beperkingsgronden, voorschriften, beëindigingsgronden en overtredingen uit art. 2–11. Zie ook de toelichting bij APV 2:3 en 2:77. De belangenafweging en de kwalificatie van de concrete manifestatie worden aangeleverd.
- [x] APV 2:1 lid 5 neemt een `Manifestatie` (`Apv.H2.art2_1_lid5_uitgezonderd`); welke soort het is, is een feit.
- [x] APV 2:24 leden 1 e en 2 c nemen een `Manifestatie` (`Apv.H2.Art2_24_Activiteit.manifestatie`).

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:18 a, 3:19 en 3:21 lid 2 → via APV 1:1 art. 1 leden 1–2 (openbare plaats). Volg art. 6 lid 2 Grondwet voor de uitzondering.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 4:6 lid 3 → [Voorziening](H04/Voorziening.lean): `Situatie.voorziet`, gebruikt in `Apv.H4.art4_6_lid3_uitgezonderd`. De wet voorziet zodra art. 3, 4, 8 of 10 op de situatie van toepassing is, ook zonder concrete maatregel (interpretatiekeuze).
- [x] 4:8 en toelichting, en toelichting 4:15 → via APV 1:1 art. 1 leden 1–2 (openbare plaats), inclusief verwijzing naar art. 6 lid 2 Grondwet.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:14, 5:17 en 5:36 lid 1 a gebruiken de kwalificatie openbare plaats → art. 1 leden 1–2 via APV 1:1. Volg art. 6 lid 2 Grondwet.

## Lean-modules

Importeer `wetgeving.WetOpenbareManifestaties` voor de artikelen 1–11, verdeeld over `H01` tot en met `H05` volgens de paragrafen van de wet. De regeling voor Bonaire, Sint Eustatius en Saba en het overgangsrecht vallen buiten deze uitwerking voor Nissewaard. De strafbepaling gebruikt de wettelijke boetecategorie als invoer voor een eventuele uitwerking van het boetebedrag.
