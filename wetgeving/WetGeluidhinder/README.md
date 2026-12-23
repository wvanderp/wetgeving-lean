# Wet geluidhinder

- [x] Bron: toestand 1 mei 2017 (`BWBR0003227_2017-05-01_0.xml`), geldend op 31 december 2023. `H01/Begrippen.lean`: art. 1, "geluidsgevoelige ruimte" en "woning". Alleen deze begrippen zijn nodig voor de APV; de zone- en wegverkeersregels zijn niet gemodelleerd.
- [x] Koppelpunt APV 4:5 lid 1 c: `art1_geluidsgevoeligeRuimte (r : Ruimte)` vervangt het veld `geluidsgevoeligeRuimte` van `Apv.H4.Meetlocatie.inpandigeWoning`. `art1_woning` gebruikt het [Besluit geluidhinder](../BesluitGeluidhinder/README.md) (met de uitzonderingen van art. 1.3) en het [Activiteitenbesluit](../ActiviteitenbesluitMilieubeheer/README.md) ("gevoelige gebouwen").

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

[Wet geluidhinder op 31 december 2023](https://wetten.overheid.nl/BWBR0003227/2023-12-31)

- [x] APV 4:5 lid 1 c → art. 1 (geluidsgevoelige ruimte in een woning). Volg ook de categorieën gevoelige gebouwen en terreinen waar art. 1.1 Activiteitenbesluit een koppeling legt.
