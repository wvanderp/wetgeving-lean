# Algemene wet bestuursrecht

BWBR0005537, [brontekst](https://wetten.overheid.nl/BWBR0005537/2024-02-09).

## Uitgewerkt

- [Brondocument](https://wetten.overheid.nl/BWBR0005537/2024-02-09). De [officiële consolidatie vanaf 1 januari 2024](https://puc.overheid.nl/mp-bundels/doc/PUC_33354_10/20240101/) gold op 9 februari 2024.
- [H04](H04/) (namespace `Wetgeving.Awb`) bevat de relevante regels voor buitenbehandelingstelling, beslistermijn, termijnmededeling en opschorting uit art. 4:5 en 4:13–4:15, en de regels voor beschikkingen van rechtswege uit art. 4:20a–4:20f.
- Voor art. 4:20b telt rechtsgeldige bekendmaking van een reëel besluit binnen de beslistermijn. Verlening van rechtswege, inwerkingtreding en de termijn voor bekendmaking hebben eigen datums. Zie ook [ABRvS 201908580/1/R2](https://www.raadvanstate.nl/uitspraken/%40121753/201908580-1-r2/).
- Hoofdstuk 1 staat er helemaal in:
  - [H01/Bestuursorgaan.lean](H01/Bestuursorgaan.lean): art. 1:1, met alle uitzonderingen van lid 2 en de terugkeer van lid 3.
  - [H01/Begrippen.lean](H01/Begrippen.lean): art. 1:2 (belanghebbende) en 1:3 (besluit, beschikking, aanvraag, beleidsregel).
  - [H01/Rechtsbescherming.lean](H01/Rechtsbescherming.lean): art. 1:4 (bestuursrechter) en 1:5 (bezwaar en beroep). Art. 1:4 lid 3 is gelezen als de volledige maatstaf voor gerechten van de rechterlijke macht.
  - [H01/Reikwijdte.lean](H01/Reikwijdte.lean): art. 1:6 (uitgesloten hoofdstukken) en 1:7–1:9 (uitvoering van bindende EU-besluiten).
- [H02/Verkeer.lean](H02/Verkeer.lean): art. 2:1–2:6. Art. 2:4 lid 2 ("waakt ertegen") is streng gelezen, als een verplichting om het resultaat te bereiken.
- [H02/ElektronischVerkeer.lean](H02/ElektronischVerkeer.lean): art. 2:13–2:17, gekoppeld aan art. 4:5 (geweigerde aanvraag) en 6:9 (tijdig bezwaar). Dit is de tekst van de peildatum. Afdeling 2.3 is per 1 januari 2026 vervangen; voor latere feiten klopt deze module dus niet.
- [H03/Zorgvuldigheid.lean](H03/Zorgvuldigheid.lean): art. 3:1 lid 1 en 2, 3:2 en 3:3. `afdeling3_2_voldaan` voegt daar art. 3:4 aan toe. Bij art. 3:3 is één vreemd doel al te veel; volgens een ruimere lezing telt alleen het doel dat de doorslag gaf.
- [H03/Advisering.lean](H03/Advisering.lean): afdeling 3.3 (art. 3:5–3:9a). `afdeling3_3_geldt` zegt of de afdeling geldt, `afdeling3_3_voldaan` of aan art. 3:7–3:9 is voldaan. Is er geen adviestermijn, dan blijft een ontbrekend advies hier een beletsel (art. 3:6 lid 2); een andere lezing neemt een redelijke termijn aan. De doorwerking in de motivering (art. 3:49 en 3:50) ontbreekt nog.
- [H03/OpenbareVoorbereiding.lean](H03/OpenbareVoorbereiding.lean): afdeling 3.4 (art. 3:10–3:18), op de echte kalender en met art. 12–14 [Bekendmakingswet](../Bekendmakingswet/README.md). `Terinzagelegging.laatsteDag` geeft het einde van de zienswijzentermijn, `art3_18_uitersteDag` de laatste dag om te beslissen. Gekozen lezingen:
  - Kennisgeving op dezelfde dag als de terinzagelegging is nog "voorafgaand" (art. 3:12 lid 1).
  - Bij intrekking gelden de twaalf weken ook zonder aanvraag (art. 3:18 lid 3 onder a), en de vier weken zonder zienswijzen bij elk besluit (lid 4). Een andere lezing beperkt beide tot besluiten op aanvraag, omdat lid 1 alleen daarover gaat.
  - Afdeling 4.1.1 (art. 3:10 lid 3) is nog niet uitgewerkt, op een deel van art. 4:5 na; hier staat alleen wanneer zij geldt.
- [H03/Bekendmaking.lean](H03/Bekendmaking.lean): art. 3:40–3:42, met de [Bekendmakingswet](../Bekendmakingswet/README.md). `art3_40_werktOp lichaam adressering bekendmaking tijdstip dag` is het koppelpunt voor elk aanwijzings- of gebiedsbesluit.
- [H04/Dwangsom.lean](H04/Dwangsom.lean): art. 4:17, 4:18 en 4:20. Geef `AlgemeneTermijnenwet.verschuif` mee als `corrigeerEinddag` om de termijnen op de echte kalender te rekenen.
- [H05/Toezicht.lean](H05/Toezicht.lean): art. 5:11–5:20. `art5_11_toezichthouder` (lid 1 is `.bijWettelijkVoorschrift`, lid 2 `.krachtensWettelijkVoorschrift werkt`), `art5_15_magBetreden`, `art5_16a_voldaan` (met de [Wet op de identificatieplicht](../WetOpDeIdentificatieplicht/README.md)). Art. 5:12 lid 3 gebruikt de [Regeling model legitimatiebewijs](../RegelingModelLegitimatiebewijsAwb/README.md).
- [H05/Herstelsancties.lean](H05/Herstelsancties.lean): art. 5:1, 5:2, 5:21, 5:24, 5:25, 5:27, 5:28, 5:30–5:32b. `last_voldoet` is het koppelpunt; art. 5:27 lid 2 gebruikt de [Algemene wet op het binnentreden](../AlgemeneWetOpHetBinnentreden/README.md).
- [H08/VoorlopigeVoorziening.lean](H08/VoorlopigeVoorziening.lean): art. 8:81–8:84 en 8:41 lid 2 en 5. `Voorzieningregime` bevat de drie punten waarop de [Wet tijdelijk huisverbod](../WetTijdelijkHuisverbod/README.md) en art. 154a lid 10 [Gemeentewet](../Gemeentewet/README.md) afwijken.
- [H03/Belangenafweging.lean](H03/Belangenafweging.lean) (art. 3:1 lid 2 en 3:4) en [H06/Gelijkstelling.lean](H06/Gelijkstelling.lean) (art. 6:2 en 8:1), voor de [zaak over consulaire bijstand in Gaza](../../../Rechtspraak/RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md). De uitzonderingen van art. 8:3–8:6 staan er niet in.
- Voor de [zaak over aanmaningskosten in Renkum](../../../Rechtspraak/GerechtshofArnhemLeeuwarden/AanmaningskostenRenkumHof2025/README.md): [H06/Termijnen.lean](H06/Termijnen.lean) (art. 6:7–6:11 en 6:15 lid 3), [H06/NietTijdigBeslissen.lean](H06/NietTijdigBeslissen.lean) (art. 6:12 en 6:20), [H07/Bezwaar.lean](H07/Bezwaar.lean) (art. 7:2, 7:3, 7:10 en 7:15) en [H08/Uitspraak.lean](H08/Uitspraak.lean) (art. 8:70, 8:74, 8:75 en 8:113). Opschorting en verder uitstel (art. 7:10 lid 2 en 4) staan er niet in.
