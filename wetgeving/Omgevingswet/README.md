# Omgevingswet

APV 1:1, 1:2 lid 3, 1:4 lid 3, 1:5 lid 2 en 1:6 lid 2.

[Brondocument](https://wetten.overheid.nl/BWBR0037885/2024-02-09)

- [x] Formaliseer de begrippen bouwwerk, gebouw (`art1_1_gebouw`), beperkingengebied, beperkingengebiedactiviteit en omgevingsplanactiviteit uit [bijlage A](H01/Begrippen.lean). APV 1:1 kan de eerste kwalificaties afleiden uit constructie- en gebiedsgegevens.
- [x] Formaliseer de vergunningplicht voor omgevingsplanactiviteiten en de hoofdregel voor het bevoegd gezag bij een enkelvoudige aanvraag in [art. 5.1 lid 1 a en 5.8](H05/Vergunning.lean). Leg het algemene overgangscriterium vast in [art. 22.8](H22/Overgangsrecht.lean).
- [x] Bijlage A uitgebreid met weg, waterstaatswerk, beperkingengebied (`Gebied`), houtopstand en vellen; art. 1.2, 1.7, 1.7a en 1.8 (algemene zorgplicht) in [Begrippen](H01/Begrippen.lean).
- [x] Bevoegd gezag bij één en bij meer activiteiten: art. 5.1–5.4 en 5.8–5.12 in [BevoegdGezag](H05/BevoegdGezag.lean), met de aanwijzingen uit het [Omgevingsbesluit](../Omgevingsbesluit/README.md) (afdeling 4.1). Koppelpunt voor APV 1:1 "bevoegd gezag": `Wetgeving.Omgevingsbesluit.art4_1_bevoegdGezag`.
- [x] Is een APV-vergunning een omgevingsvergunning (APV 1:2 lid 3, 1:4 lid 3, 1:5 lid 2, 1:6 lid 2, 2:10 lid 8)? Art. 22.8 met art. 2.1a Omgevingsbesluit: `Wetgeving.Omgevingsbesluit.art2_1a_isOmgevingsvergunning`. Kappen (4:11) en uitweg (2:12) wel, 2:11 alleen bij een planologische vergunningplicht, de rest niet.
- [x] Omgevingsplan en voorbereidingsbesluit: art. 2.4, 2.7, 4.1, 4.2, 4.4, 4.14 en 22.1 in [Omgevingsplan](H02/Omgevingsplan.lean). "Strijd met het omgevingsplan" is een berekening over planregels.
- Bevinding: art. 2.7 lid 1 Ow met art. 2.1 Omgevingsbesluit wil regels die de leefomgeving wijzigen alleen in het omgevingsplan, maar art. 22.4 stelt dat uit tot een nog te bepalen tijdstip. APV 2:10–2:12, 4:11 en 5:18 kunnen zolang in de APV blijven staan (`art2_7_lid1_magInVerordening`).
- Bevinding: art. 10.2 noemt tekens en elektrische geleidingen, maar geen verlichtingsarmaturen (`art10_2_bord_wel_lantaarn_niet`). APV 2:21 houdt dus voor lantaarns aan gevels zelfstandige betekenis.
- Interpretatiekeuzes: een beperkingengebied zonder regels is geen beperkingengebied; art. 10 "voorziet" pas als er een gedoogplicht *bestaat*, niet al als zij kan worden opgelegd.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0037885/2024-02-09)

- [x] 2:21 lid 2 → `H10/Gedoogplichten.lean`, `art10_voorziet` op `Art10_2_Feiten` (gedoogplicht van rechtswege, art. 10.2) en een eventuele `Gedoogplichtbeschikking` (art. 10.11, 10.13–10.21a). Vervangt `owHfst10` in `Apv.H2.art2_21_gedoogplicht`.
- [x] 2:28b lid 1 a, 2:37b lid 3 b, 2:38 lid 5, 2:38a lid 5 en 2:39 lid 3 b → `H02/Omgevingsplan.lean`, `art2_4_strijdMetOmgevingsplan` op een `Omgevingsplan`, een locatie en een activiteit. Vervangt de parameters `strijdOmgevingsplan`.
- [x] 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4 → bijlage A (`art1_1_weg`, `art1_1_waterstaatswerk`, `Gebied`, `art1_1_beperkingengebiedactiviteitBij`). Voor de uitzondering zelf: `beperkingengebied_rijksregels`; 2:14 lid 3 → `apv2_14_voorziet`. Welke rijksregels gelden staat in het [Besluit activiteiten leefomgeving](../BesluitActiviteitenLeefomgeving/README.md).

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:7 lid 1 k → `H16/VoorbereidingOmgevingsplan.lean`, `art16_30_strijdMetPlanOfOntwerp` (geldend plan of bekendgemaakte ontwerpwijziging). 3:9 lid 1 g → `art2_4_strijdMetOmgevingsplan`. Gekoppeld in `Apv.H3.art3_7_Situatie.strijdMetPlanOfOntwerp`.
- Alleen in de toelichting van de APV, dus niet uitgewerkt: volg het overgangsrecht voor het tijdelijke omgevingsplan en de oudere bestemmingsplannen in de toelichting 3:2, 3:4 en 3:10.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] 4:11 via 1:1 → `H05/BevoegdGezag.lean` en art. 22.8 (`art22_8_isOmgevingsvergunning`), ingevuld door het [Omgevingsbesluit](../Omgevingsbesluit/README.md). De datumgrens staat in `H22/Overgangsrecht.lean` (`inwerkingtreding`, `laatsteDagOudRecht`).
- [x] [Voorzieningen](H04/Voorzieningen.lean): `apv4_6_voorziet`, `apv4_6a_voorziet`, `apv4_6b_voorziet`, `apv4_13_voorziet`. 4:18 → `OmgevingsplanNissewaard.kampeerterreinBestemd`. APV 4:1, 4:5 lid 1 c, 4:6a en 4:13 lid 1 → inwerkingtreding op 1 januari 2024 als grens voor de historische doelversies. 4:6 lid 3, 4:6a–b lid 2 en 4:13 lid 3 → bepaal welke regel bij of krachtens de wet het onderwerp en de situatie dekt. 4:11 via 1:1 → art. 5.1, 5.8 e.v. en 22.8 (vergunningplicht en bevoegd gezag bij voortgezette gemeentelijke regels). 4:18 lid 1 → art. 2.4 en hoofdstuk 22 (omgevingsplan en overgang).

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] [Voorzieningen](H04/Voorzieningen.lean): `beperkingengebied_rijksregels` (5:20, 5:24, 5:25, 5:30), `apv5_25_voorziet`, `apv5_32_voorziet`. 5:18 en 5:23 → `OmgevingsplanNissewaard.strijdMetOmgevingsplan`. 5:5 lid 2 en 5:34 lid 1 → datum 1 januari 2024 als grens voor de historische Wm. 5:18 leden 3 en 6 en 5:23 lid 3 → art. 2.4, 4.14 e.v. en hoofdstuk 22. 5:20 lid 1, 5:24 lid 4 en 5:25 lid 3 → art. 1.1 en bijlage (beperkingengebiedactiviteit, weg en waterstaatswerk), art. 5.1 en de toepasselijke uitvoeringsregels. 5:25 lid 3, 5:30 lid 2 en 5:32 lid 3 → toepasselijke regel per activiteit en locatie.

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Zie de hierboven vermelde doelbron.

- [x] Aan de kant van de Omgevingswet: `Omgevingsbesluit.art2_1a_isOmgevingsvergunning` bepaalt welke APV-vergunning onder art. 5.1 lid 1 a valt; de strafbaarstelling zelf hoort bij de WED. 6:1 lid 3 via WED en APV 2:10–2:12 → art. 5.1 lid 1 a en 22.8 met de regels voor uit de verordening voortgezette vergunningplichten. Onderzoek per voorschrift de juridische koppeling van de WED aan de omgevingsvergunning.

## Voorzien bij of krachtens de Omgevingswet

- De algemene zorgplicht (art. 1.6 en 1.7) telt niet als "voorzien". Anders zou geen enkele APV-bepaling met deze uitzondering nog iets betekenen.
- Op straat voorziet de wet nooit in hinder door geluid of dieren (`overlast_op_straat_niet_voorzien`).
- **Interpretatiekeuze** `kapstokTelt` (= `true`, de letterlijke lezing), voor de hele APV op één plek vastgelegd in [Voorzieningen](H04/Voorzieningen.lean). Op een erf of in een bouwwerk hangt het antwoord af van de lezing van art. 22.18 en 22.20 van het omgevingsplan (`overlast_in_tuin_hangt_af_van_lezing`). Met de gekozen lezing gelden APV 4:6 en 4:6a daar niet (`kapstokTelt_erf_en_bouwwerk`).
