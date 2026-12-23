# Scheepvaartverkeerswet

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Doelbron: [Scheepvaartverkeerswet](https://wetten.overheid.nl/BWBR0004364/2024-02-09).

Bron: BWB-toestand `2021-07-01_0` (geldend van 1 juli 2021 tot 1 juli 2025), uit de BWB-repository.

- [x] Art. 1 en 2 (`H01/Begrippen.lean`): scheepvaartweg en bevoegd gezag (`art2_bevoegdGezag`). Lid 2 (territoriale zee) is weggelaten: Nissewaard ligt niet aan zee.
- [x] Art. 3, 5 en 42 (`H02/Verkeerstekens.lean`): belangen, verkeerstekens en regelruimte van de gemeente.
- [x] **Koppelpunt** voor 5:24 lid 4: `art5_voorziet` op een `Voorwerp` levert `.scheepvaartverkeerswet` in `Apv.H5.Waterregeling`. De wet zelf regelt alleen verkeerstekens; steigers en meerpalen niet (`art5_steiger`). Regels krachtens art. 4 lopen via het [Binnenvaartpolitiereglement](../Binnenvaartpolitiereglement/README.md), dat de APV apart noemt.
- [ ] Bevinding: APV 5:24 noemt "de Scheepvaartverkeerswet" zonder "bij of krachtens", anders dan bij de Telecommunicatiewet. Verkeersbesluiten en reglementen krachtens de wet vallen er letterlijk niet onder, behalve het BPR.
- [ ] Besluit administratieve bepalingen scheepvaartverkeer: alleen procedure voor verkeersbesluiten, geen afhankelijkheid van de APV-normen; niet uitgewerkt.
- [x] 5:24 lid 4 en toelichting bij de waterafdeling → art. 1–4 en 42 (begrippen, bevoegd gezag, doelen, regels en lokale regelruimte). Volg het Vaststellingsbesluit BPR, het BPR en het Besluit administratieve bepalingen scheepvaartverkeer.
