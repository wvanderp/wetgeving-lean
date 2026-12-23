# Zondagswet

[Brondocument](https://wetten.overheid.nl/BWBR0002120/2024-02-09)

- [x] Alle artikelen in `H01`, bron toestand 1 april 1994 (`BWBR0002120_1994-04-01_0.xml`), geldend op 9 februari 2024. `H01/Verboden.lean`: art. 1 (gelijkgestelde dagen; lid 2 alleen voor art. 2), art. 2–6 (verboden, ontheffingen, uitzonderingen) en art. 5a (provinciale aanwijzingen), met art. 7 lid 4 als kenmerk van de dag. `H01/Slotbepalingen.lean`: art. 7 lid 1–3 (grenzen voor gemeentelijke verordeningen en besluiten), art. 8 en 10 (straf: hechtenis ten hoogste twee maanden of geldboete tweede categorie; overtredingen), art. 12 en 13. Art. 9 en 11 zijn vervallen.
- [x] "Voorzien" voor APV 4:6 lid 3 en 5:32 lid 3: `art3_voorziet` (zondag in de zin van art. 1 lid 1, hoorbaar op meer dan 200 meter) en `art4_voorziet` (openbare vermakelijkheid onder art. 4 lid 1 of krachtens lid 2). Gekoppeld in `Apv.H4.Art4_6_Situatie.zondagswet` en `Apv.H5.art5_32_lid3_zondagswet`.
- [x] Samenhang met de [Winkeltijdenwet](../Winkeltijdenwet/README.md): de dagen van art. 1 lid 1 zijn ook dagen waarop winkels dicht moeten (`art1_lid1_winkelsDicht`); voor art. 1 lid 2 geldt dat niet (Goede Vrijdag 10.00 uur, `art1_lid2_winkelsOpen`).
- [ ] Bevinding: art. 3 lid 2 zondert uitingen bij vergaderingen en betogingen uit, art. 5 lid 2 alleen samenkomsten tot belijden en wandeltochten zonder muziek. Een betoging op een openbare plaats op zondag voor 13 uur is dus verboden, al mag het geluid ervan wel (`art5_betogingVerboden`). Dat beperkt art. 9 Grondwet voor een doel (zondagsrust) dat niet in art. 9 lid 2 staat (`art5_buitenGrondwetArt9`); art. 120 Grondwet sluit toetsing uit.
- [ ] Bevinding: art. 3 lid 3 staat ontheffing alleen "voor de tijd na 13 uur" toe, art. 4 lid 3 kent die grens niet. Een vermakelijkheid om 11.00 uur kan ontheffing krijgen, het geluid ervan (hoorbaar op meer dan 200 meter) niet (`art3_art4_ontheffingVerschil`).
- [ ] Bevinding: art. 8 stelt overtreding van het verbod krachtens art. 4 lid 2 niet strafbaar (`art8_art4_lid2_nietStrafbaar`); de verordening moet zelf een strafbepaling geven (art. 154 Gemeentewet).
- [x] `H01/Kalender.lean`: `Tijdstip.op` leidt zondag en feestdagen af uit de datum.
- [ ] Bevinding: de termijn van art. 5a lid 1 (18 maanden na 27 april 1988) is verlopen; nieuwe tradities kunnen niet meer worden aangewezen (`art5a_lid1_verlopen`). Welke aanwijzingen voor Nissewaard (en de voormalige gemeenten Spijkenisse en Bernisse) bestaan, en of Nissewaard onder art. 5a lid 2 valt, is niet onderzocht: invoer via `Art5a_Aanwijzingen`.
- [x] De AMvB van art. 4 lid 4 is het [Besluit van 27 november 1953](../BesluitArt4Lid4Zondagswet/README.md); `art4_lid4_openbareVermakelijkheid` past haar toe. Of iets een vermakelijkheid in de gewone betekenis is, blijft een feit.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0002120/2024-02-09)

- [x] APV Toelichting 2:3 en 2:29 → bescherming zondagsrust (art. 3–5 en art. 7).

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 4:6 lid 3 → art. 3–4 en overige toepasselijke bepalingen over hoorbaar geluid en openbare vermakelijkheden. Selecteer de regel per situatie en tijdstip.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:32 lid 3 → art. 3–4 en overige toepasselijke bepalingen over hoorbaar geluid en openbare vermakelijkheden, afhankelijk van rit, tijdstip en locatie.
