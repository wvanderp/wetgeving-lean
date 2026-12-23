# Wetboek van Strafrecht

## Boek 2 en de voorziening

- [x] [Boek2/GevaarEnVernieling.lean](Boek2/GevaarEnVernieling.lean): art. 157, 158, 161bis, 161ter, 161sexies,
  161septies, 162, 163, 350, 351, 351bis en 352. Koppelpunt: `Situatie.voorziening` en `Situatie.voorziet` berekenen
  uit de feiten welke bepalingen van Boek 2 en van art. 427 en 429 vervuld zijn.
- [x] [Boek2/GeweldZedenMensenhandel.lean](Boek2/GeweldZedenMensenhandel.lean): koppelpunt
  `BewezenMisdrijf.geweldZedenOfMensenhandel` voor APV 3:7 lid 1 c en 3:9 lid 2 h.
- [x] Boek 3 is aangevuld met art. 427 onder 4° en 5° en art. 429 onder 2° en 4°–6°.
- [x] Gekoppeld: APV 2:11 lid 3 en 2:23 lid 2 met `Situatie.voorziet` (`Apv.H2.art2_11_lid3_uitgezonderd`,
  `Apv.H2.art2_23_lid2_uitgezonderd`). APV 5:24 lid 4 en 5:28 lid 2 zijn in hoofdstuk 5 gekoppeld. APV 3:7 lid 1 c en
  3:9 lid 2 h zijn gekoppeld: `Apv.H3.Veroordeling.geweldZeden`.
- [x] Koppelpunt APV 2:73a lid 5 en 2:73b lid 3: `Situatie.voorziet`, gebruikt in `art2_73a_lid5_voorzien` en `art2_73b_lid3_voorzien`.
- Interpretatie: het wetboek definieert "geweldsdelict" en "zedendelict" niet. Zedendelict = een strafbepaling uit
  Titel XIV. Geweldsdelict = art. 287–291, Titel XX, of een misdrijf waarvan de omschrijving geweld noemt; is geweld
  daar één van meer middelen, dan moet het bewezen zijn. Misdrijven buiten Boek 2 en oud recht zijn niet opgenomen.
- "Voorziet" telt alleen het voltooide feit. Poging en deelneming tellen niet mee.
- Bevinding: opzettelijke schade aan een gemeentelijk waterstaatswerk valt vrijwel altijd onder art. 350 of 351. APV
  5:28 houdt dan vooral betekenis voor schade door onachtzaamheid en voor veranderingen zonder schade.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0001854/2024-02-09)

Formalisering: BWB-toestand `BWBR0001854_2024-01-01_0` (geldend van 1 januari 2024 tot 1 juli 2024, dus op de peildatum), uit de BWB-repository.

- [x] Boek 1 (`Boek1/Straffen.lean`): art. 1 (legaliteit, gunstigste bepaling), 9 (hoofd- en bijkomende straffen, taakstraf), 18 (duur hechtenis), 23 (geldboete en de zes categorieën; bedragen per 1 januari 2024: € 515 tot € 1.030.000, met de verhouding van lid 9), 74 leden 1 en 2 onder a (transactie) en 91 (Boek 1 geldt ook voor verordeningen).
- [x] Boek 3 (`Boek3/Overtredingen.lean`): art. 424, 426bis, 427 onder 1°, 2°, 3° en 6°, 429 onder 1° en 3°, 431, 437 (handelaar, gedragingen a–g, ongeregelde goederen), 437bis en 437ter, met hun strafbedreigingen. `Voorziening` legt vast in welke situatie het wetboek "voorziet".
- [x] APV 2:17 lid 2 → art. 427, aanhef en onder 1° of 3° (`art2_17_lid2_srVoorziet`, `art2_17_wijkt_voor_427`). 2:32 en 2:66 → art. 437 leden 1 en 2 (`Art437_Aanwijzing`, ingevuld door [UitvoeringsbesluitArt437](../UitvoeringsbesluitArt437/README.md)). 2:47 lid 2 → art. 424, 426bis en 431 (`art2_47_wijkt_voor_431`). 2:67–2:68 → art. 437ter lid 1 (`art2_67_2_68_strafbaar_via_437ter`; lid 2 is strenger dan 2:68 a: `art2_68_a_ruimerDan437ter`). 2:73 lid 3 → art. 429, aanhef en onder 1° (`art2_73_lid3_voorzien`).
- [x] APV 2:11 lid 3 en 2:23 lid 2 → het hele wetboek, als `Voorziening` (lijst van vervulde delictsomschrijvingen); voorbeeld: art. 427 onder 6° bij versperring van een ijsvlakte op een openbare waterweg (`art2_23_wijkt_voor_427_onder6`).
- [x] 2:73a lid 5 en 2:73b lid 3 → samenloop met toepasselijke strafbepaling; `Situatie.voorziet`. De volgende artikelen staan alleen in de toelichting en zijn geen afhankelijkheid van een norm. Toelichting 2:1, 2:3, 2:35–2:37, 2:48, 2:50, 2:53–2:55, 2:62 en 2:78 → onder meer art. 138, 139, 143–146, 184, 285b, 424, 425 en 438; 2:66–2:68 → ook art. 416–417ter en 437quater (Boek 2, misdrijven, niet uitgewerkt).
- [x] Art. 437 lid 1 verwijst naar het [Uitvoeringsbesluit ex artikel 437](../UitvoeringsbesluitArt437/README.md) (aanwijzing handelaar en regels voor de aantekening) en, onder c, naar art. 552 van het [Wetboek van Strafvordering](../WetboekVanStrafvordering/README.md) (opsporingsambtenaren).
- [ ] Interpretatiekeuzes: "voorzien door" = de delictsomschrijving is in de concrete situatie vervuld; bij art. 426bis hoort "met een of meer anderen" bij het opdringen en het volgen, niet bij het belemmeren.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:7 lid 1 i en lid 2 b → art. 9 lid 1 a (hoofdstraffen; `art9_lid1_a_geldboete`) en art. 74 lid 2 a (transactie; `art74_lid2_a_geldsomToegestaan`). `Apv.H3.Afdoening.hoofdstraffen` en `Apv.H3.art3_7_lid1_h_zwaar` gebruiken `Straf` en `Hoofdstraf`.
- [x] APV 3:7 lid 1 h en lid 2 a, 3:7 lid 1 c en g, 3:9 lid 2 h en 3:17 lid 2 e → bepaal de toepasselijke strafbare feiten voor geweld, zeden en mensenhandel (Boek 2). Toelichting 3:2 → art. 273f lid 1 onder 3° en 5° (begrip prostitutie).

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:34 lid 5 → art. 429 onder 1° en 3° (`Art5_34_Situatie` gebruikt `Art429_Onder1` en `Art429_Onder3`; `art5_34_wijkt_voor_429_onder3`).
- [x] 5:24 lid 4 en 5:28 lid 2 → selecteer toepasselijke strafbepaling, in het bijzonder art. 162–163 en 427 onder 6 uit toelichting 5:24 (art. 427 onder 6° is uitgewerkt) en art. 350–351 bij beschadiging waar relevant. Toelichting 5:13 → vergelijk art. 435e en historische rechtspraak voor besloten kring en gedrukt materiaal. Gekoppeld in `Apv.H5` (`Water.lean`).

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Zie de hierboven vermelde doelbron.

- [x] 6:1 leden 1–2 → art. 23 (boetecategorieën: `boetecategorieen2024`, `art6_1_bedragen_peildatum`: € 5.150 en € 515), art. 18 (`art6_1_binnen_sr`), art. 9 lid 2 (taakstraf alleen bij lid 1: `art6_1_taakstraf`). Toelichting 6:1 → art. 437ter: 2:66–2:68 staan niet in 6:1 en worden via art. 437ter gestraft (`art6_1_heling_via_437ter`).
- [ ] 6:1 → art. 1 en 91 zijn uitgewerkt maar nog niet aan APV 6:1 en 6:6 gekoppeld (werking van strafbepalingen in de tijd; vergelijk de overgangsbepaling). Toelichting 6:1 → art. 426 (historische rechtspraak) nog uit te werken. Bij verordening strafbaar gestelde feiten zijn overtredingen: art. 154 lid 4 van de [Gemeentewet](../Gemeentewet/README.md).
