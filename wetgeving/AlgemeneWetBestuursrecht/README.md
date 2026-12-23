# Algemene wet bestuursrecht

Gedeelde aanvraagbegrippen en de toelichting bij APV 1:2, 1:3 en 1:6.

[Brondocument](https://wetten.overheid.nl/BWBR0005537/2024-02-09).
De [officiële consolidatie vanaf 1 januari 2024](https://puc.overheid.nl/mp-bundels/doc/PUC_33354_10/20240101/)
gold op de APV-peildatum van 9 februari 2024.

## Lean-model

[H01](H01/) en [H04](H04/) (namespace `Wetgeving.Awb`) bevatten de begrippen uit art. 1:1 en 1:3, de relevante regels voor buitenbehandelingstelling,
beslistermijn, termijnmededeling en opschorting uit art. 4:5 en 4:13–4:15, en de regels voor
beschikkingen van rechtswege uit art. 4:20a–4:20f.

- APV 1:2 en 3:3 lid 3 gebruiken de opschortingsberekening. Alleen dagen na ontvangst
  waarop de termijn loopt tellen mee. De aanvraag in APV 1:2 om een omgevingsvergunning
  blijft buiten het bereik van die APV-termijn.
- De toepasselijkheidskeuzes uit hoofdstuk 2 kunnen worden doorgegeven aan
  `art1_2_beschikkingVanRechtswege` of rechtstreeks aan `Awb.art4_20b_beschikking`.
  APV 2:64 lid 6 heeft een eigen functie die de termijn en de verlening combineert.
  Hoofdstuk 5 gebruikt `Apv.H1.LexSilentio`. Voor APV 3:3 lid 4 is bewezen
  dat geen fictieve beschikking ontstaat.
- Voor art. 4:20b telt rechtsgeldige bekendmaking van een reëel besluit binnen de
  beslistermijn. Verlening van rechtswege, inwerkingtreding en de termijn voor
  bekendmaking hebben eigen datums. Zie ook [ABRvS 201908580/1/R2](https://www.raadvanstate.nl/uitspraken/%40121753/201908580-1-r2/).

Het dossier levert de toepasselijke opschortingsgronden, eventuele kalendercorrectie,
rechtsgeldige bekendmaking en open normen zoals noodzakelijkheid. De berekening van
art. 4:20d geeft de eerste mogelijke dwangsomdag en het tarief voor een vastgesteld
aantal dagen. Art. 4:8, 4:19 en 6:2 zijn niet uitgewerkt: geen APV-norm gebruikt ze.

- [x] [H01/Begrippen.lean](H01/Begrippen.lean): ook art. 1:3 lid 4 (`art1_3_beleidsregel`) en 1:6 onder a.
- [x] [H03/Bekendmaking.lean](H03/Bekendmaking.lean): art. 3:40–3:42, met de
  [Bekendmakingswet](../Bekendmakingswet/README.md). `art3_40_werktOp lichaam adressering bekendmaking tijdstip dag`
  is het koppelpunt voor elk aanwijzings- of gebiedsbesluit in de APV.
- [x] [H04/Dwangsom.lean](H04/Dwangsom.lean): art. 4:17, 4:18 en 4:20. Geef `AlgemeneTermijnenwet.verschuif` mee als
  `corrigeerEinddag` om de termijnen op de echte kalender te rekenen.
- [x] [H05/Toezicht.lean](H05/Toezicht.lean): art. 5:11–5:20. `art5_11_toezichthouder` (APV 6:2: lid 1 is
  `.bijWettelijkVoorschrift`, lid 2 `.krachtensWettelijkVoorschrift werkt`), `art5_15_magBetreden`,
  `art5_16a_voldaan` (met de [Wet op de identificatieplicht](../WetOpDeIdentificatieplicht/README.md)).
- [x] [H05/Herstelsancties.lean](H05/Herstelsancties.lean): art. 5:1, 5:2, 5:21, 5:24, 5:25, 5:27, 5:30–5:32b.
  `last_voldoet` is het koppelpunt voor APV 2:79; art. 5:27 lid 2 gebruikt de
  [Algemene wet op het binnentreden](../AlgemeneWetOpHetBinnentreden/README.md).
- [x] Gekoppeld via APV 6:2: 3:2 en 3:20 (`Apv.H3.art3_2_bezoeker`, `Apv.H3.art3_20_magVerwijderingsbevelGeven`).
- [x] Gekoppeld: APV 2:79 (`Apv.H2.art2_79_kanLastOpleggen`, vormen van de last).
- [x] Gekoppeld: APV 6:2 met `art5_11_toezichthouder` (`Apv.H6.art6_2_awb5_11`).
- Bevindingen: art. 5:15 geeft een toezichthouder geen toegang tot een woning zonder toestemming; APV 6:3 is daarvoor de
  afzonderlijke grondslag. Het model van het legitimatiebewijs (art. 5:12 lid 3) staat in een
  ministeriële regeling en raakt geen APV-norm.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0005537/2024-02-09)

- [x] APV 2:10 lid 8, 2:25 lid 9, 2:28 lid 4, 2:29 lid 10, 2:37b lid 5, 2:38a lid 14, 2:39 lid 4, 2:64 lid 6, 2:67 lid 3, 2:72 lid 2, 2:73a lid 4 en 2:78 lid 6 → § 4.1.3.3, art. 4:20a–4:20f. 2:79 leden 2–3 → titel 5.3 (bestuursdwang en dwangsom).

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:3 lid 4 → § 4.1.3.3, art. 4:20a–4:20f. Volg voor 3:3 lid 3 en 3:11 art. 4:5 en 4:13–4:15 (aanvraag, aanvang en opschorting), en voor 3:2 en 3:20 art. 5:11 (toezichthouder).

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV Toelichting 4:2 lid 3 → art. 1:3, 3:40–3:42, 7:1 en 8:1 (gebiedsbesluit, bekendmaking, bezwaar en beroep). Toelichting 4:11 en de vervallen 4:12 → historisch § 4.1.3.3, mede via Wabo art. 3.9 lid 3.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Doelbron: [Algemene wet bestuursrecht](https://wetten.overheid.nl/BWBR0005537/2024-02-09).

- [x] 5:2 lid 5, 5:3 lid 3 en 5:13 lid 5 sluiten § 4.1.3.3, art. 4:20a–4:20f, uit; 5:6 lid 4, 5:7 lid 3, 5:8 lid 5 en 5:36 lid 4 verklaren die van toepassing. Volg art. 4:5 en 4:13–4:15 voor aanvraag en termijn, en art. 1:3 en 3:40 e.v. voor besluiten. 5:13 lid 4 g → onderzoek kostenverhaal, in het bijzonder art. 5:25 wanneer sprake is van bestuursdwang. 5:18 lid 2 → art. 4:4–4:5; toelichting 5:34 → art. 4:5 en samenloop met de Wm.

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Zie de hierboven vermelde doelbron.

- [x] 6:2–6:3 → art. 1:3, 3:40 e.v. en 5:11–5:20 (aanwijzingsbesluit, toezicht, legitimatie, reikwijdte en grens bij woningen); art. 5:27 bij bestuursdwang. 6:5 lid 1 en toelichting → art. 1:3 en titel 4.1 (kwalificatie, status besluit, overgang aanvraag of bezwaar per dossier). Toelichting handhaving → art. 1:6 en hoofdstuk 5 (onderscheid bestuurlijke sanctie en strafrecht).
