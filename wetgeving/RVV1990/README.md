# Reglement verkeersregels en verkeerstekens 1990

APV 1:1, ‘motorvoertuig’, ‘parkeren’ en ‘voertuig’.

[Brondocument](https://wetten.overheid.nl/BWBR0004825/2024-02-09)

Bron: BWB-toestand `2023-07-01_0` (geldend van 1 juli 2023 tot 1 juli 2024), uit de BWB-repository.

- [x] Art. 1 (`H01/Begrippen.lean`): voertuigen, motorvoertuigen, gehandicaptenvoertuig, parkeren, vrachtauto, bestelauto en rijbaan. Een `RVV1990.Voertuig` bevat de kenmerken van de [Wegenverkeerswet 1994](../Wegenverkeerswet1994/README.md) (`wvw`); de bromfiets en de fiets met trapondersteuning komen daaruit. APV 1:1 ‘voertuig’, ‘motorvoertuig’ en ‘parkeren’ gebruiken nu `art1_voertuig`, `art1_motorvoertuig` en `art1_parkeren`; de APV-uitzondering voor kleine wagens blijft in hoofdstuk 1.
- [x] Bewezen: elk motorvoertuig en elke bromfiets is een voertuig, een bromfiets is geen motorvoertuig, een gehandicaptenvoertuig is geen van beide, elk motorvoertuig is een Wvw-motorrijtuig. Daarmee is de aanname `Vervoermiddel.samenhangend` in APV 1:1 een stelling geworden (`Vervoermiddel.altijdSamenhangend`).
- [x] Gehandicaptenvoertuig en Wvw-bromfiets verwijzen naar elkaar; `art1_gehandicaptenvoertuig_vastPunt` bewijst dat de gekozen volgorde aan beide definities voldoet.
- [ ] Interpretatiekeuze: "gemotoriseerde voertuigen" in de definitie van motorvoertuig gelezen als gemotoriseerde vervoermiddelen, omdat "voertuigen" zelf de motorvoertuigen opsomt. "Fiets" en "wagen" zijn ongedefinieerd en dus invoer.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 4:6b, 4:7 en 4:13 lid 1 b → via APV 1:1 art. 1, ‘motorvoertuig’, ‘voertuig’ en ‘parkeren’ (gekoppeld via `H1.Vervoermiddel.rvv`). Voertuigkwalificaties volgen de toestand die op 9 februari 2024 gold.
- [x] 4:6c → art. 1, trefwoord ‘vrachtauto’ (`H4.art4_6c_vrachtauto_rvv`: de APV-vrachtauto is de RVV-vrachtauto). Het bepalingsteken ‘onder a’ is verouderd.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Doelbron: [Reglement verkeersregels en verkeerstekens 1990](https://wetten.overheid.nl/BWBR0004825/2024-02-09).

- [x] 5:2–5:11 en 5:32–5:33 → via APV 1:1 relevante definities in art. 1, waaronder parkeren, voertuig en motorvoertuig.
- [x] 5:8a → art. 1 vrachtauto (via APV 4:6c, `art4_6c_vrachtauto_rvv`); 5:10 → art. 1 rijbaan (`H5.art5_10_nietRijbaan`).
- [x] 5:33 lid 3 a → art. 29 lid 1 (`H02/Signalen.lean`; `H5.art5_33_lid3a_art29`). Interpretatiekeuze: APV "geneeskundige hulpverlening" = RVV "spoedeisende medische hulpverlening"; letterlijk is de APV ruimer.
- [x] Welke andere hulpverleningsdiensten de minister heeft aangewezen: `art29_dienst` in de [Regeling optische en geluidssignalen 2009](../RegelingOptischeEnGeluidssignalen2009/README.md) bepaalt de invoer van `andereHulpverleningsdienst`.
- [ ] De parkeer- en stilstaanverboden van art. 23–24 (§ 9–10) zijn niet uitgewerkt; vergelijk ze met APV 5:2–5:10 op overlap.
