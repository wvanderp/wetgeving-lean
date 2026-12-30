# Algemene wet bestuursrecht

BWBR0005537, toestand van 2026-12-17, [brontekst](https://wetten.overheid.nl/BWBR0005537/2026-12-17).

## Gewijzigd sinds de toestand van 1 januari 2024

De tekst van alle artikelen en bijlagen is met een script vergeleken. Gewijzigd zijn:

- **2:7–2:27** (afdeling 2.3, nieuw): iedereen mag berichten in een procedure elektronisch sturen, ook als het bestuursorgaan die weg niet heeft geopend. Regels over kennisgeving, onbezorgbare berichten, storingen en bewijslast. **2:3 lid 3**: doorzenden hoeft niet als uit een elektronisch bericht niet blijkt aan wie.
- **4:3a en 8:40a**: vervallen. De ontvangstbevestiging staat nu in 2:17. Voor de bestuursrechter geldt afdeling 2.3 niet meer.
- **4:4 lid 2**: een formulier vraagt niet meer dan nodig, of zegt dat antwoorden niet hoeft. **4:5 lid 5**: soms geen kans op herstel. **4:17**: lid 4 vervallen, lid 5–7 zijn nu 4–6.
- **4:113, 8:41, 8:109**: nieuwe bedragen. **8:41 lid 6**: bij betalingsonmacht geen niet-ontvankelijkheid. **11:2**: griffierecht en aanmaningsvergoeding stijgen niet meer verplicht mee met de prijzen.
- **7:14, 7:27**: art. 2:24 geldt niet bij bezwaar en administratief beroep.
- **8:16, 8:18**: een gewraakte rechter onthoudt zich van behandeling; een kennelijk ongegrond verzoek kan zonder zitting. Lid 3–5 van 8:18 zijn nu 4–6.
- **9:36, 9:36a**: de geheimhouding van lid 5 staat nu in 9:36a, dat ook geldt voor onderzoek uit eigen beweging.
- **Bijlage 1–3**: onder meer de Energiewet voor de Elektriciteitswet 1998 en de Gaswet, de Cyberbeveiligingswet, en beroep tegen het luchthavenverkeerbesluit.

De oude bedragen en de oude afdeling 2.3 zijn niet bewaard: geen uitspraak in dit project rekent ermee.

## Uitgewerkt

Alle 563 artikelen die `lake exe wetgeving dekking AlgemeneWetBestuursrecht` telt, hebben een regel in Lean, ook die van de drie bijlagen. Vervallen artikelen (zoals 4:3a, 8:13a, 8:40a, 8:55a, 8:73, 8:73a en 11:1) staan er niet in. De nummers 8:96–8:103 en 10:24 bestaan niet.

Wat dat niet betekent:

- Oordelen zijn invoer: of een termijn redelijk is, een bezwaar kennelijk ongegrond of een belang groot genoeg, rekent Lean niet uit.
- Waar de wet artikelen "van overeenkomstige toepassing" verklaart, staat er soms alleen een lijst van die artikelen.
- De bijlagen nemen de tekst letterlijk over. Of een besluit aan een voorwaarde als "voor zover het betreft …" voldoet, is invoer. De genoemde regelingen staan er alleen met hun naam in en tellen niet mee als verwijzing.
- Art. 7:15 lid 4, 7:28 lid 5, 8:46 lid 3 en 8:63 lid 1 staan er alleen in als verwijzing naar een andere regeling.
- Van art. 8:36c gelden twee teksten naast elkaar, afhankelijk van de soort zaak. Welke zaken digitaal moeten, staat niet in het BWB-bestand; `Zaaksoort` is daarom invoer.

Afwijkingen en fouten in de wettekst staan in [BEVINDINGEN.md](BEVINDINGEN.md).

### Bron en hoofdstuk 1–3

- Hoofdstuk 1 staat er helemaal in:
  - [H01/Bestuursorgaan.lean](H01/Bestuursorgaan.lean): art. 1:1, met alle uitzonderingen van lid 2 en de terugkeer van lid 3.
  - [H01/Begrippen.lean](H01/Begrippen.lean): art. 1:2 (belanghebbende) en 1:3 (besluit, beschikking, aanvraag, beleidsregel).
  - [H01/Rechtsbescherming.lean](H01/Rechtsbescherming.lean): art. 1:4 (bestuursrechter) en 1:5 (bezwaar en beroep). Art. 1:4 lid 3 is gelezen als de volledige maatstaf voor gerechten van de rechterlijke macht.
  - [H01/Reikwijdte.lean](H01/Reikwijdte.lean): art. 1:6 (uitgesloten hoofdstukken) en 1:7–1:9 (uitvoering van bindende EU-besluiten).
- [H02/Verkeer.lean](H02/Verkeer.lean): art. 2:1–2:6. Art. 2:4 lid 2 ("waakt ertegen") is streng gelezen, als een verplichting om het resultaat te bereiken.
- [H02/ElektronischVerkeer.lean](H02/ElektronischVerkeer.lean): art. 2:7–2:27, gekoppeld aan art. 4:5 (geweigerde of verkeerd verzonden aanvraag), 6:8, 6:9 en 6:11 (bezwaartermijn). Dit is de tekst vanaf 1 januari 2026; voor oudere feiten klopt deze module niet. Art. 2:10 lid 2 is nog niet in werking. Gekozen lezingen:
  - Het verbod om de elektronische weg voor te schrijven (art. 2:7 lid 2) geldt in beide richtingen.
  - Een bericht dat een tijdelijke regeling uitzondert (art. 2:13 lid 4), kan nog wel als het bestuursorgaan de weg heeft geopend.
  - Art. 2:16 lid 2 (niet reageren) geldt letterlijk voor elk bericht, ook voor een bezwaarschrift.
  - Na een storing van een aantal dagen is een overschrijding van evenveel dagen altijd verschoonbaar (art. 2:21 lid 3).
- [H03/Zorgvuldigheid.lean](H03/Zorgvuldigheid.lean): art. 3:1 lid 1 en 2, 3:2 en 3:3. `afdeling3_2_voldaan` voegt daar art. 3:4 aan toe. Bij art. 3:3 is één vreemd doel al te veel; volgens een ruimere lezing telt alleen het doel dat de doorslag gaf.
- [H03/Advisering.lean](H03/Advisering.lean): afdeling 3.3 (art. 3:5–3:9a). `afdeling3_3_geldt` zegt of de afdeling geldt, `afdeling3_3_voldaan` of aan art. 3:7–3:9 is voldaan. Is er geen adviestermijn, dan blijft een ontbrekend advies hier een beletsel (art. 3:6 lid 2); een andere lezing neemt een redelijke termijn aan. De doorwerking in de motivering (art. 3:49 en 3:50) staat in [H03/Motivering.lean](H03/Motivering.lean).
- [H03/OpenbareVoorbereiding.lean](H03/OpenbareVoorbereiding.lean): afdeling 3.4 (art. 3:10–3:18), op de echte kalender en met art. 12–14 [Bekendmakingswet](../Bekendmakingswet/README.md). `Terinzagelegging.laatsteDag` geeft het einde van de zienswijzentermijn, `art3_18_uitersteDag` de laatste dag om te beslissen. Gekozen lezingen:
  - Kennisgeving op dezelfde dag als de terinzagelegging is nog "voorafgaand" (art. 3:12 lid 1).
  - Bij intrekking gelden de twaalf weken ook zonder aanvraag (art. 3:18 lid 3 onder a), en de vier weken zonder zienswijzen bij elk besluit (lid 4). Een andere lezing beperkt beide tot besluiten op aanvraag, omdat lid 1 alleen daarover gaat.
- [H03/SamenhangendeBesluiten.lean](H03/SamenhangendeBesluiten.lean): afdeling 3.4a (art. 3:19, informatie) en afdeling 3.5 (art. 3:20–3:29, coördinatie). `afdeling3_5_geldt` zegt of een besluit gecoördineerd wordt voorbereid, `art3_24_uitersteDag` en `art3_25_h_uitersteDag` wanneer er moet zijn beslist, `art3_29_beroep` waar beroep openstaat. Gekozen lezingen:
  - "Bevordert" in art. 3:19 lid 1 is streng gelezen: de aanvrager moet de kennisgeving hebben gekregen. Volgens een ruimere lezing is een redelijke inspanning genoeg.
  - Een te late aanvraag die buiten de coördinatie valt (art. 3:23 lid 3), is niet de "laatste aanvraag" van art. 3:24.
  - Bepaalt het coördinerend bestuursorgaan geen beslistermijn, dan geldt voor alle besluiten de langste (art. 3:25 lid 1 onder h). Volgens een andere lezing houdt elk besluit dan zijn eigen termijn.
  - Art. 3:25 lid 1 onder i werkt alleen voor besluiten die tot belanghebbenden zijn gericht, omdat art. 6:8 lid 4 daarover gaat. Dit maakt alleen verschil als bekendmaking en terinzagelegging niet op één dag vallen.
  - "Gelijktijdig" in art. 3:26 lid 2 en 3:27 lid 3 is: op dezelfde dag.
  - Wie bij één van de besluiten belanghebbende is, kan tegen het geheel in beroep (art. 3:28). Een engere lezing beperkt het beroep tot het eigen onderdeel.
- [H06/Indiening.lean](H06/Indiening.lean) (art. 6:4) en [H08/Verwijzing.lean](H08/Verwijzing.lean) (art. 8:13 en 8:14), omdat art. 3:27 en 3:29 ervan afwijken of ze van overeenkomstige toepassing verklaren. Om dezelfde reden staan art. 6:8 lid 4 en 7:1a lid 2 in [H06/Termijnen.lean](H06/Termijnen.lean) en [H07/Bezwaar.lean](H07/Bezwaar.lean).
- [H03/Bekendmaking.lean](H03/Bekendmaking.lean): art. 3:40–3:42, met de [Bekendmakingswet](../Bekendmakingswet/README.md). `art3_40_werktOp lichaam adressering bekendmaking tijdstip dag` is het koppelpunt voor elk aanwijzings- of gebiedsbesluit.
- [H03/Belangenafweging.lean](H03/Belangenafweging.lean): art. 3:1 lid 2 en 3:4, ook voor de [zaak over consulaire bijstand in Gaza](../../../Rechtspraak/RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md).
- [H03/Mededeling.lean](H03/Mededeling.lean): art. 3:43–3:45, mededeling en rechtsmiddelverwijzing.
- [H03/Motivering.lean](H03/Motivering.lean): afdeling 3.7 (art. 3:46–3:50), met art. 4:82.

### Hoofdstuk 4: beschikkingen, subsidies, geldschulden

- [H04/Aanvraag.lean](H04/Aanvraag.lean), [H04/Voorbereiding.lean](H04/Voorbereiding.lean) en [H04/Beslistermijn.lean](H04/Beslistermijn.lean): aanvraag, horen (art. 4:7–4:12) en beslistermijn, met opschorting.
- [H04/Dwangsom.lean](H04/Dwangsom.lean): art. 4:17–4:20. Geef `AlgemeneTermijnenwet.verschuif` mee als `corrigeerEinddag` om de termijnen op de echte kalender te rekenen.
- [H04/BeschikkingVanRechtswege.lean](H04/BeschikkingVanRechtswege.lean): art. 4:20a–4:20f.
  - Voor art. 4:20b telt rechtsgeldige bekendmaking van een reëel besluit binnen de beslistermijn. Verlening van rechtswege, inwerkingtreding en de termijn voor bekendmaking hebben eigen datums. Zie ook [ABRvS 201908580/1/R2](https://www.raadvanstate.nl/uitspraken/%40121753/201908580-1-r2/).
- [H04/Subsidies.lean](H04/Subsidies.lean) (art. 4:21–4:28), [H04/Subsidieverlening.lean](H04/Subsidieverlening.lean) (art. 4:29–4:41), [H04/Subsidievaststelling.lean](H04/Subsidievaststelling.lean) (art. 4:42–4:57) en [H04/BoekjaarSubsidies.lean](H04/BoekjaarSubsidies.lean) (art. 4:58–4:80). Gekozen lezingen:
  - De opschorting van art. 4:56 eindigt bij de beschikking of na dertien weken, wat het eerst komt.
  - De zeven jaar van art. 4:69 lid 2 lopen vanaf het einde van het boekjaar. Een andere lezing telt per stuk.
- [H04/Beleidsregels.lean](H04/Beleidsregels.lean): titel 4.3 (art. 4:81–4:84).
- [H04/Geldschulden.lean](H04/Geldschulden.lean) (art. 4:85–4:96), [H04/VerzuimEnRente.lean](H04/VerzuimEnRente.lean) (art. 4:97–4:103), [H04/Verjaring.lean](H04/Verjaring.lean) (art. 4:104–4:111) en [H04/Dwangbevel.lean](H04/Dwangbevel.lean) (art. 4:112–4:125). Gekozen lezingen:
  - Zonder de vermeldingen van art. 4:93 lid 2 is er geen geldige verrekening. Volgens een andere lezing is dat een motiveringsgebrek.
  - De grens in art. 4:113 is € 454, zoals in de wettekst; met `grens := 500` reken je met het bedrag uit de redactionele noot.
  - De uitzondering voor eigen fouten (art. 4:102 lid 3) geldt niet bij een te late beschikking (art. 4:100).
- [H04/Nadeelcompensatie.lean](H04/Nadeelcompensatie.lean): titel 4.5 (art. 4:126–4:131).

### Hoofdstuk 5: handhaving

- [H05/AlgemeneBepalingen.lean](H05/AlgemeneBepalingen.lean): titel 5.1 (art. 5:1–5:10a).
- [H05/Toezicht.lean](H05/Toezicht.lean): art. 5:11–5:20. `art5_11_toezichthouder` (lid 1 is `.bijWettelijkVoorschrift`, lid 2 `.krachtensWettelijkVoorschrift werkt`), `art5_15_magBetreden`, `art5_16a_voldaan` (met de [Wet op de identificatieplicht](../WetOpDeIdentificatieplicht/README.md)). Art. 5:12 lid 3 gebruikt de [Regeling model legitimatiebewijs](../RegelingModelLegitimatiebewijsAwb/README.md).
- [H05/Herstelsancties.lean](H05/Herstelsancties.lean): de eisen aan de last onder bestuursdwang en de last onder dwangsom. `last_voldoet` is het koppelpunt; art. 5:27 lid 2 gebruikt de [Algemene wet op het binnentreden](../AlgemeneWetOpHetBinnentreden/README.md).
- [H05/Bestuursdwang.lean](H05/Bestuursdwang.lean): uitvoering en kosten (art. 5:23–5:31c). Is de rechthebbende niet de overtreder, dan mag het bestuursorgaan de zaak ook onder art. 5:29 lid 4 alleen vasthouden om de bewaarkosten. Lid 4 zegt dat niet zelf; volgens een andere lezing mag het op alle kosten wachten.
- [H05/LastOnderDwangsom.lean](H05/LastOnderDwangsom.lean): betaling, invordering en verjaring (art. 5:32–5:39). Opheffen na een jaar (art. 5:34 lid 2) kan hier alleen als er nog geen dwangsom is verbeurd.
- [H05/Boete.lean](H05/Boete.lean): titel 5.4 (art. 5:40–5:54).

### Naast de Grondwet

- [Samenhang/Grondwet.lean](Samenhang/Grondwet.lean): de Awb laat het horen van de Raad van State met rust (art. 1:7 en 3:5), en geeft in bezwaar het recht op bijstand dat art. 18 Grondwet daar niet geeft (art. 2:1). Wat geen besluit is (art. 8:1), komt bij de burgerlijke rechter van art. 112 Grondwet.
- [Samenhang/GrondwetEigendom.lean](Samenhang/GrondwetEigendom.lean): nadeelcompensatie (art. 4:126) is een geval als bedoeld in art. 14 lid 3 Grondwet, maar vergoedt niet alle schade.

### Naast het Burgerlijk Wetboek

- [Samenhang/Proceskosten.lean](Samenhang/Proceskosten.lean): wat een gewonnen bezwaar (art. 7:15) of administratief beroep (art. 7:28) in 2026 oplevert volgens het Besluit proceskosten bestuursrecht.
- [Samenhang/Binnentreden.lean](Samenhang/Binnentreden.lean): de griffier heeft voor een woning een machtiging nodig, de rechter niet (art. 8:50 en 8:51 en de Algemene wet op het binnentreden).
- [Samenhang/Vreemdelingenwet.lean](Samenhang/Vreemdelingenwet.lean): art. 1:6 onder b sluit de opsluiting zelf uit, niet het oordeel van de rechter over de maatregel.
- [Samenhang/Verzuim.lean](Samenhang/Verzuim.lean): verzuim bij een bestuursrechtelijke geldschuld (art. 4:97) begint op dezelfde dag als in het BW (art. 6:83 onder a), maar kent geen beroep op overmacht.

### Naast het Wetboek van Burgerlijke Rechtsvordering

- [Samenhang/Rechtsvordering.lean](Samenhang/Rechtsvordering.lean): de geleende regels over getuigen (art. 8:33, 8:34, 8:46, 8:60 en 8:63) en de dwangsom (art. 8:55c en 8:72 lid 6). De eed is bij de bestuursrechter een keuze, een deskundige kan zich niet op zijn huwelijk beroepen, en een verbeurde dwangsom verjaart na zes maanden.
- [Samenhang/UitspraakInnen.lean](Samenhang/UitspraakInnen.lean): welke bedragen uit een uitspraak de deurwaarder kan innen (art. 8:76 met art. 430 Rv).
- [Samenhang/Belastingzaken.lean](Samenhang/Belastingzaken.lean): hoger beroep in belastingzaken. De schorsing duurt langer dan in art. 8:106 staat, en de termijn begint anders dan bij de rechtbank.
- [Samenhang/Basisregistratie.lean](Samenhang/Basisregistratie.lean): een aangetekende brief die terugkomt na een verhuizing (art. 8:38 met art. 2.20 Wet basisregistratie personen).

### Hoofdstuk 6 en 7: bezwaar en administratief beroep

- [H06/Behandeling.lean](H06/Behandeling.lean): eisen aan het bezwaar- of beroepschrift, ontvangst, doorzending en afdoening (art. 6:1, 6:3, 6:5, 6:6, 6:13–6:17 en 6:21–6:24).
- [H06/Gelijkstelling.lean](H06/Gelijkstelling.lean) (art. 6:2 en 8:1), [H06/Termijnen.lean](H06/Termijnen.lean) (art. 6:7–6:11), [H06/NietTijdigBeslissen.lean](H06/NietTijdigBeslissen.lean) (art. 6:12 en 6:20) en [H06/NieuwBesluit.lean](H06/NieuwBesluit.lean) (art. 6:19).
- [H06/MedeBetrekking.lean](H06/MedeBetrekking.lean): de constructie die art. 4:19, 4:125, 5:31c, 5:39 en 6:19 delen.
- [H07/Bezwaar.lean](H07/Bezwaar.lean) (art. 7:1–7:3, 7:10 en 7:15), [H07/Horen.lean](H07/Horen.lean) (art. 7:4–7:9 en 7:16–7:23), [H07/BeslissingOpBezwaar.lean](H07/BeslissingOpBezwaar.lean) (art. 7:11–7:14a) en [H07/AdministratiefBeroep.lean](H07/AdministratiefBeroep.lean) (art. 7:24–7:28). "Herroepen" in art. 7:28 lid 2 omvat hier vernietigen; anders kan het artikel nooit werken (zie de bevindingen).
- De [zaak over aanmaningskosten in Renkum](../../../Rechtspraak/GerechtshofArnhemLeeuwarden/AanmaningskostenRenkumHof2025/README.md) gebruikt de termijnen, het bezwaar en [H08/Uitspraak.lean](H08/Uitspraak.lean).

### Hoofdstuk 8: beroep bij de bestuursrechter

- [H08/Bevoegdheid.lean](H08/Bevoegdheid.lean): art. 8:2–8:9 en 8:105, met bijlage 2, art. 8.
- [H08/Kamers.lean](H08/Kamers.lean): art. 8:10–8:12b.
- [H08/Verwijzing.lean](H08/Verwijzing.lean): art. 8:13 en 8:14.
- [H08/Wraking.lean](H08/Wraking.lean): art. 8:15–8:20. Een gewraakte rechter handelt alleen nog als dat geen uitstel duldt, ook als het verzoek buiten de zitting is gedaan.
- [H08/Partijen.lean](H08/Partijen.lean): art. 8:21–8:32a.
- [H08/Getuigen.lean](H08/Getuigen.lean): art. 8:33–8:36.
- [H08/DigitaalProcederen.lean](H08/DigitaalProcederen.lean): art. 8:36a–8:36g.
- [H08/Verzending.lean](H08/Verzending.lean): art. 8:37–8:40.
- [H08/Griffierecht.lean](H08/Griffierecht.lean): art. 8:41, 8:109 en 8:114, met bijlage 3, art. 1.
- [H08/Vooronderzoek.lean](H08/Vooronderzoek.lean): art. 8:41a–8:51.
- [H08/BestuurlijkeLus.lean](H08/BestuurlijkeLus.lean): art. 8:51a–8:51d, 8:80a en 8:80b.
- [H08/BijzondereBehandeling.lean](H08/BijzondereBehandeling.lean): versneld, vereenvoudigd en verzet (art. 8:52–8:55).
- [H08/NietTijdig.lean](H08/NietTijdig.lean): art. 8:55b–8:55f.
- [H08/Zitting.lean](H08/Zitting.lean): art. 8:56–8:65.
- [H08/Uitspraak.lean](H08/Uitspraak.lean) en [H08/Uitspraakregels.lean](H08/Uitspraakregels.lean): afdeling 8.2.6 (art. 8:66–8:80).
- [H08/VoorlopigeVoorziening.lean](H08/VoorlopigeVoorziening.lean) en [H08/VoorzieningVervolg.lean](H08/VoorzieningVervolg.lean): titel 8.3 (art. 8:81–8:87). `Voorzieningregime` bevat de drie punten waarop de [Wet tijdelijk huisverbod](../WetTijdelijkHuisverbod/README.md) en art. 154a lid 10 [Gemeentewet](../Gemeentewet/README.md) afwijken.
- [H08/Schadevergoeding.lean](H08/Schadevergoeding.lean): titel 8.4 (art. 8:88–8:95).
- [H08/HogerBeroep.lean](H08/HogerBeroep.lean): titels 8.5 en 8.6 (art. 8:104–8:119).

Gekozen lezingen:

- Tegen een algemeen verbindend voorschrift staat beroep open als bijlage 2 dat uitdrukkelijk zegt, hoewel art. 8:3 die uitzondering zelf niet noemt.
- "De rechtbank te Haarlem" (bijlage 2, art. 8 lid 5) is de rechtbank Noord-Holland. "Ressort" in dat artikel is het gebied van een gerechtshof.
- Art. 8:21 lid 3: spoed is in beide gevallen vereist. Het kan ook alleen horen bij een vertegenwoordiger die niet beschikbaar is.
- Art. 8:42 lid 1, tweede zin: de vier weken lopen vanaf het verzoek om een verweerschrift.
- Art. 8:51: alleen de griffier heeft een machtiging nodig.
- Art. 8:54a: wanneer de termijn begint, zegt het artikel niet; dat is invoer.
- Art. 8:55b lid 3: de dertien weken lopen, net als in lid 1, vanaf een compleet beroepschrift.
- Art. 8:57 lid 2: "tenzij" partijen worden benadeeld, hoort alleen bij onderdeel d.
- Art. 8:80a geldt ook voor een opdracht op grond van art. 8:51d.
- Art. 8:93: van onderdeel a en b telt wat het eerst komt.
- Art. 8:111: intrekken kan ook voordat de termijn begint.
- Art. 8:118: wie bij een mondelinge intrekking afwezig is, kan het verzoek schriftelijk doen.

### Hoofdstuk 9–11 en de bijlagen

- [H09/Klachtbehandeling.lean](H09/Klachtbehandeling.lean) (art. 9:1–9:16) en [H09/Ombudsman.lean](H09/Ombudsman.lean) (art. 9:17–9:36a). De uitzondering in art. 9:8 lid 1 onder d, voor niet tijdig beslissen, geldt niet als beroep kón worden ingesteld.
- [H10/Mandaat.lean](H10/Mandaat.lean) (art. 10:1–10:23), [H10/Goedkeuring.lean](H10/Goedkeuring.lean) (art. 10:25–10:32) en [H10/Vernietiging.lean](H10/Vernietiging.lean) (art. 10:33–10:45). Gekozen lezingen:
  - Een besluit buiten de grenzen van het mandaat wordt niet aan de mandaatgever toegerekend (art. 10:2).
  - Na een rechterlijke uitspraak sluit art. 10:28 alleen strijdige rechtsgronden uit; een andere grond uit de wet (art. 10:27) blijft mogelijk.
- [H11/Slotbepalingen.lean](H11/Slotbepalingen.lean): art. 11:2–11:4. Of de indexering van art. 11:2 rekent met het afgeronde of het onafgeronde bedrag van het jaar ervoor, is invoer.
- [Bijlagen/RechtstreeksBeroep.lean](Bijlagen/RechtstreeksBeroep.lean) (bijlage 1), [Bijlagen/Bevoegdheidsregeling.lean](Bijlagen/Bevoegdheidsregeling.lean) (bijlage 2) en [Bijlagen/VerlaagdGriffierecht.lean](Bijlagen/VerlaagdGriffierecht.lean) (bijlage 3, art. 2). [Bijlagen/Vermelding.lean](Bijlagen/Vermelding.lean) zoekt een besluit op. Staat een besluit er meer dan eens in, dan bepaalt de volgorde in het model welke vermelding telt.
