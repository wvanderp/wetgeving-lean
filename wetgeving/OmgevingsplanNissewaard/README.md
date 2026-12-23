# Omgevingsplan gemeente Nissewaard

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[CVDR696526 versie 1, geldend op de peildatum](https://lokaleregelgeving.overheid.nl/CVDR696526/1)

- [x] `strijdMetOmgevingsplan` in [Plan](H22/Plan.lean). APV 2:28b lid 1 a, 2:37b lid 3 b, 2:38 lid 5, 2:38a lid 5 en 2:39 lid 3 b → locatiegebonden activiteit- en gebruiksregels van het tijdelijke omgevingsplan. Selecteer de regeling en ruimtelijke besluiten die golden op 9 februari 2024.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:28b lid 1 a → `art2_28b_lid1a_strijdOmgevingsplan`.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:37b lid 3 b → `art2_37b_lid3_moetWeigeren`; 2:39 lid 3 b → `art2_39_lid3_moetWeigeren`.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] `strijdMetOmgevingsplan`; voor een bekendgemaakte ontwerpwijziging `Omgevingswet.art16_30_strijdMetPlanOfOntwerp`. APV 3:7 lid 1 k en 3:9 lid 1 g → [CVDR696526 versie 1](https://lokaleregelgeving.overheid.nl/CVDR696526/1), toepasselijke locatiegebonden gebruiksregels en bij 3:7 ook de officieel bekendgemaakte ontwerpwijziging. Toelichting 3:2, 3:4 en 3:10 bespreekt oudere bestemmingsplannen; selecteer het ruimtelijk besluit per locatie. Gekoppeld in `Apv.H3.art3_7_Situatie.strijdMetPlan` en `strijdMetPlanOfOntwerp`.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] `kampeerterreinBestemd`; bruidsschatregels in het [Invoeringsbesluit](../InvoeringsbesluitOmgevingswet/README.md). APV 4:18 lid 1 → [CVDR696526 versie 1](https://lokaleregelgeving.overheid.nl/CVDR696526/1), locatiegebonden kampeerbestemming en bijbehorende planregels. 4:2–4:5 → volg in het tijdelijke plan de regels van de bruidsschat, in het bijzonder art. 22.63–22.73 (geluid en festiviteiten) en 22.239 (sportverlichting). 4:6, 4:6a–b en 4:13 → toepasselijke hinder- en opslagregels per locatie.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Doelbron: [Omgevingsplan gemeente Nissewaard](https://lokaleregelgeving.overheid.nl/CVDR696526/1).

- [x] `strijdMetOudPlan` (lid 3) en `strijdMetOmgevingsplan` (lid 6 en 5:23 lid 3). 5:18 leden 3 en 6 en 5:23 lid 3 → op de peildatum geldende planregels per standplaats- of marktlocatie, inclusief tijdelijk deel en doorwerkende besluiten. Noteer de kaart, lokale planidentificatie en toepasselijke gebruiksregel. Gekoppeld in `Apv.H5` (`art5_18_lid3_grond`, `art5_18_lid6_grond`, `art5_23_lid3_moetWeigeren`).

## Bronnen en grenzen

- [CVDR696526 versie 1](https://lokaleregelgeving.overheid.nl/CVDR696526/1) was niet op te halen: de server geeft een foutpagina (HTTP 500) en het open-dataregister geen treffer. De plantekst is gelezen in [Gemeenteblad 2026, 333682](https://zoek.officielebekendmakingen.nl/gmb-2026-333682.pdf). Die uitgave is van na de peildatum, maar bevat volgens de gemeente alleen technische aanpassingen.
- De hoofdstukken 2 tot en met 21 zijn daarin nog "[Gereserveerd]", en de eerste wijziging van het plan wordt nog voorbereid. Het nieuwe deel van het plan was op 9 februari 2024 dus leeg.
- **Niet ingevuld:** de bestemmingsplannen, beheersverordeningen en voorbereidingsbesluiten per perceel. Zij staan niet in de plantekst. `LokaalDeel` is daarvoor de invoer; per locatie op te zoeken in het Omgevingsloket. Het bestemmingsplan in `voorbeeld_bestemmingsplan` is verzonnen.

**Bevindingen**

- Zonder ouder plan is er nergens een kampeerterrein in de zin van APV 4:18: de rijksregels bestemmen niets (`kampeerterrein_alleen_door_oud_plan`).
- APV 5:18 lid 3 is naast lid 6 overbodig, behalve voor een exploitatieplan bij een omgevingsvergunning (`art5_18_lid3_volgt_uit_lid6`).
- Overtreding van de geluidnormen is ook strijd met het omgevingsplan, en dus een weigeringsgrond voor een openbare inrichting (`voorbeeld_geluid`).
