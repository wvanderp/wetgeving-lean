# Marktverordening Nissewaard 2015

CVDR353987, [brontekst](https://lokaleregelgeving.overheid.nl/CVDR353987/1).

## Uitgewerkt

- [Inrichtingsplan Weekmarkt Nissewaard 2015, CVDR396232/2](https://lokaleregelgeving.overheid.nl/CVDR396232/2) in `H01/Weekmarkt.lean`: marktdagen, tijden, terreinen en uitgezonderde dagen (`plan_art1_marktOp`).
- Koppelpunt, gekoppeld in `APVNissewaard2020.H5.Collegemarkt.ingesteld`, voor APV 5:14 lid 2 b, 5:17 lid 2 a en 5:22 lid 2 a: `opWeekmarkt`. Het college stelt de markten in (Gemeentewet 160 lid 1 onder g, zie `Gemeentewet.art160_lid1_g_marktbesluitOrgaan`).
- Marktverordening art. 3, 7 lid 4, 9 lid 2, 14 lid 1 en 18 (`art3_verboden`, `art7_lid4_vervaltVoorDeDag`, `art9_lid2_komtInAanmerking`, `art14_lid1_verboden`, `art18_binnenGemeentewet`).
- Art. 7 lid 4 en 9 lid 2 sluiten aan bij 08.30 uur (`art7_art9_halfNegen`). Art. 9 lid 3 laat alleen een langere termijn toe dan vier marktdagen (`art9_vierMarktdagen`).
- Art. 20 en [art. 16 Grondwet](../../../Rijk/Grondwet/README.md) in `Samenhang/Grondwet.lean`.

## Niet uitgewerkt

- Over art. 3 lid 7 (aan wie een vergunning kan worden verleend) is nog geen stelling.
- Niet gevonden: een instellingsbesluit voor een jaarmarkt (`jaarmarktbesluit = .nietGevonden`).
- Niet uitgewerkt: de selectiepunten (art. 5), overschrijving (art. 6), intrekking (art. 7 leden 1–3) en het overgangsrecht (art. 19).
