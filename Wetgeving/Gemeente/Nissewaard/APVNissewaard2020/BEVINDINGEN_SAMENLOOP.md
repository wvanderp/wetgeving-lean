# Bevindingen bij de samenloop met andere regelingen

Wat opviel toen de APV aan andere regelingen werd gekoppeld, per regeling.

## Activiteitenbesluit milieubeheer

- art. 2.21 lid 1 stelt alleen vrij "voor zover de naleving van deze normen redelijkerwijs niet kan worden gevergd". APV 4:2 lid 1 en 4:3 lid 1 stellen zonder die voorwaarde vrij (`naleving_te_vergen_geenVrijstelling`). Het maximum van tien dagen in APV 4:3 blijft binnen de twaalf van het besluit.
- art. 3.148 geldt ook voor inrichtingen type C (art. 3), maar APV 4:2 en 4:3 alleen voor type A en B (APV 4:1). Een sportcomplex type C krijgt dus geen vrijstelling voor de verlichting (`typeC_verlichting`).
- Het besluit noemt "reclame" niet. APV 4:15 lid 2 werkt daarom alleen via de zorgplicht tegen lichthinder van een inrichting; bij verkeersgevaar door een onverlicht bord blijft het APV-verbod gelden (`reclame_zonderLicht_ofInrichting`).

## Alcoholwet (voorheen Drank- en Horecawet)

- APV 2:48 noemt de Drank- en Horecawet; de wet heet in de geldende tekst Alcoholwet. Gelezen als dezelfde wet.
- Een openbare inrichting zonder alcohol is geen horecabedrijf in de zin van art. 1 (`art1_horecabedrijf_vereistAlcohol`). De uitzondering van APV 2:48 lid 2 a helpt dus alleen terrassen waar ook alcohol wordt geschonken.
- **Een overdekt winkelcentrum valt buiten APV 2:48.** "Openbare plaats" sluit gebouwen uit (art. 1 lid 2 Wet openbare manifestaties). Ligt een overdekte passage of stationshal in een aangewezen gebied, dan geldt het drankverbod er niet voor volwassenen (`gebouw_alleenMinderjarig`). Alleen huisregels of de Wet personenvervoer 2000 helpen daar.
- APV 2:48 begint bij achttien jaar en art. 45 Alcoholwet stopt daar. Samen dekken zij elke leeftijd (`gebied_geldtVoorIedereen`), maar met een verschil: een dichte fles is voor een volwassene toegestaan en voor een minderjarige niet (`dichteFles`).
- APV 2:28d vraagt een leeftijd van 18 jaar, art. 8 lid 1 a vraagt 21 jaar voor leidinggevenden van een horecabedrijf. Beide gelden naast elkaar.

## Algemene termijnenwet

- Art. 1 lid 2 sluit teruggerekende termijnen uit van de verschuiving: "ten minste vier weken vóór", "tien werkdagen voor" enz. in APV 1:2, 3:3, 4:2, 4:3, 5:13 en 5:24 worden dus niet verlengd (`art1_lid1_vanToepassing true = false`). Art. 2 kent die uitzondering niet met zoveel woorden; het model past art. 2 alleen vooruit toe.
- De wet kent het begrip "werkdag" niet. `werkdagenTussen` telt de dagen die volgens art. 3 meetellen; dat is een interpretatiekeuze voor de APV.

## Algemene wet bestuursrecht

- art. 5:15 geeft een toezichthouder geen toegang tot een woning zonder toestemming; APV 6:3 is daarvoor de afzonderlijke grondslag. Het model van het legitimatiebewijs (art. 5:12 lid 3) staat in een ministeriële regeling en raakt geen APV-norm.

## Algemene wet inzake rijksbelastingen

- APV 3:7 lid 2 b verwijst naar art. 76 lid 3 onder a. Dat onderdeel bestaat op 9 februari 2024 niet (`art76_lid3_geenOnderdeelA`): lid 3 gaat over het horen bij een geldboete boven € 2.000. Een fiscale strafbeschikking telt wel mee via 3:7 lid 1 i. De oude tekst, met de transactie in lid 3 onder a, gold tot 1 juli 2011 en blijft gelden voor voorwaarden van vóór die dag (`art76_onderdelenOp`).

## Arbeidsomstandighedenwet

- Werken er alleen zelfstandigen, dan verplicht de wet niet tot bedrijfshulpverlening (`alleenZelfstandigen_geenPlicht`); de APV stelt de eis aan de beheerder dan zelfstandig.

## Bekendmakingswet

- Het gemodelleerde art. 6 geldt sinds de Wet elektronische publicaties. De APV is op 28 april 2020 bekendgemaakt, onder de toen geldende Gemeentewet. Die oude tekst staat in `H09/Bekendmaking2020.lean` van de [Gemeentewet](../../../Rijk/Gemeentewet/README.md) en geeft dezelfde dag; de feiten van plaatsing in het gemeenteblad en de dag zijn invoer.

## Besluit activiteiten leefomgeving

- Op gemeentelijke wegen stelt het Bal nooit regels (`art8_1_gemeenteweg_niet`). De uitzondering voor wegen in de APV werkt daar alleen via de provinciale of waterschapsverordening.

## Besluit bouwwerken leefomgeving

- APV 1:1 verwijst voor ‘gebouw’ naar bijlage I bij dit besluit, maar die bijlage definieert ‘gebouw’ niet. De definitie staat in bijlage A bij de [Omgevingswet](../../../Rijk/Omgevingswet/README.md) en geldt via art. 1.1 lid 1 van die wet ook voor dit besluit. Het model leest de verwijzing zo.

## Besluit geluidhinder

- art. 1.1 lid 1 d wijst alleen ruimten aan in scholen, zorggebouwen en kinderdagverblijven. In een gewone woning voegt "verblijfsruimte" in APV 4:5 lid 1 c dus niets toe (`woning_geenVerblijfsruimte`).

## Besluit geluidproduktie sportmotoren

- Bevinding (`APVNissewaard2020.H5.art5_32_crossmotor_zonder_kenteken`): voor crossmotoren zonder kenteken blijft van APV 5:32 alleen het aanwezig hebben over (lid 1, slot); de rit zelf valt altijd onder het besluit. APV 5:32 houdt betekenis voor voertuigen met vier wielen of een kenteken (`art1_vierWielen`).

## Besluit voertuigen

- Een verlopen keuring is op zichzelf geen "gebrek". APV 5:4 vraagt dat het voertuig "als gevolg van … gebreken" niet kan of mag rijden; `art4_keuringsplicht` kan de invoer `nietEenvoudigTeVerhelpenGebrek` dus niet vervangen. Dat blijft een feit (`APVNissewaard2020.H5.art5_4_verlopenKeuring`).

## Bouwbesluit 2012

- Het besluit is per 1 januari 2024 ingetrokken; APV 2:37a is niet aangepast. Het model gebruikt de laatst geldende tekst (BWBR0030461, toestand 2023-09-07). Het begrip logiesgebouw is hier ruimer dan in het Bbl: het Bbl eist dat het gebouw(deel) alleen logiesfuncties en nevenfuncties daarvan heeft. `art1_1_logiesgebouw_ruimer_dan_bbl` geeft een gemengd pand waarin de uitkomst voor 2:37a verschilt.

## Burgerlijk Wetboek

- "ontzet uit het ouderlijk gezag of de voogdij" bestaat niet meer. In de toestand van 1 november 2014 kenden 1:269 en 1:327 ontzetting; het geldende recht kent alleen beëindiging (1:266, 1:327). Letterlijk gelezen is APV 3:7 lid 1 b leeg voor maatregelen naar geldend recht (`ontzet_letterlijk_leegNaarGeldendRecht`). De gronden verschillen ook: slecht levensgedrag en een veroordeling zijn geen grond meer.
- 5:33 lid 3 d noemt huurders, pachters en zakelijk gerechtigden, geen bruikleners. Een bruiklener is wel rechthebbende (APV 1:1) maar niet vrijgesteld (`bruikleen_en_erfdienstbaarheid_verschillen`).

## Landelijk collecterooster CBF

- De CBF-weken beginnen op zondag; APV 5:13 lid 4 onder a staat inzamelen alleen van maandag tot en met zaterdag toe. Van elke toegewezen week zijn dus zes dagen bruikbaar.
- Op zondag 7 november 2027 zijn het Diabetes Fonds en Alzheimer Nederland allebei aan de beurt (`diabetesFonds2027_overlap`). In Nissewaard maakt het niet uit: op zondag mag geen van beide collecteren.

## Gemeentewet

- art. 160 lid 1 heeft op 9 februari 2024 geen onderdeel h (`art160_lid1_geenOnderdeelH`). APV 5:14 lid 2 b, 5:17 lid 2 a en 5:22 lid 2 a verwijzen er toch naar; bedoeld is onderdeel g (jaarmarkten en marktdagen), zoals APV 2:24 lid 1 c.
- APV 2:77 lid 2 geeft de burgemeester de camerabevoegdheid voor "andere voor een ieder toegankelijke plaatsen" in het algemeen. Art. 151c lid 1 en 7 vragen "bij verordening aan te wijzen plaatsen". Een plaats die niet bij verordening is aangewezen, valt in het model onder `Art151c_Plaats.andere` (`art151c_gebouwNietAangewezen`). Of 2:77 lid 2 als aanwijzing van de hele categorie geldt, is niet uitgemaakt; beide lezingen staan in `APVNissewaard2020.H2.Art2_77_Lezing`.
- APV 2:10 lid 7 en 3:2 beperken de burgemeester tot publieke gebouwen en erven. Bij een openbare samenkomst of vermakelijkheid buiten zo'n gebouw wijzen zij het college aan, terwijl art. 174 lid 3 de uitvoering bij de burgemeester legt (voorbeeld in `APVNissewaard2020.H3`).

## Hygiënerichtlijn voor seksbedrijven en sekswerkers

- De APV noemt de richtlijn niet; alleen de toelichting verwijst naar de LCHV-uitgave van september 2013. Dat deze richtlijn de “algemene eisen in de branche” bevat, is uitleg.

## Invoeringsbesluit Omgevingswet

- Op een erf of terrein en in een bouwwerk is dat anders: art. 22.18 lid 2 en 22.20 lid 3 noemen overlast door geluid en dieren uitdrukkelijk. Telt dat als "voorzien", dan verliezen APV 4:6 en 4:6a daar hun werking. De toelichting noemt het een "kapstokartikel" voor wat niet elders is geregeld. De keuze is daarom een parameter, `kapstokTelt`.
- Onversterkte muziek telt alleen mee omdat de APV haar regelt (art. 22.70 lid 1 onder i en APV 4:5).
- APV 4:2, 4:3 en 4:5 verwijzen naar het Activiteitenbesluit van vóór 2024. Zij blijven gelden door art. 8.2.2; de normen waarvan zij afwijken staan nu in art. 22.63 en 22.239.

## Invoeringswet Omgevingswet

- Een exploitatieplan bij een omgevingsvergunning wordt geen deel van het omgevingsplan (art. 4.6 lid 1 onder m). Alleen voor zo'n plan heeft APV 5:18 lid 3 naast lid 6 nog betekenis (`art4_6_strijd_oud_plan_is_strijd_omgevingsplan`, `art4_6_exploitatieplan_bij_vergunning_niet`).

## Omgevingsbesluit

- art. 2.1a hanteert art. 2.2 Wabo, waarvan onder d eist dat er "tevens" een planologisch verbod geldt. Of APV 2:11 een omgevingsvergunning oplevert, verschilt daardoor per locatie. Dat bepaalt of APV 1:2, 1:4, 1:5 en 1:6 op die vergunning van toepassing zijn.

## Omgevingswet

- art. 2.7 lid 1 Ow met art. 2.1 Omgevingsbesluit wil regels die de leefomgeving wijzigen alleen in het omgevingsplan, maar art. 22.4 stelt dat uit tot een nog te bepalen tijdstip. APV 2:10–2:12, 4:11 en 5:18 kunnen zolang in de APV blijven staan (`art2_7_lid1_magInVerordening`).
- art. 10.2 noemt tekens en elektrische geleidingen, maar geen verlichtingsarmaturen (`art10_2_bord_wel_lantaarn_niet`). APV 2:21 houdt dus voor lantaarns aan gevels zelfstandige betekenis.

## Opiumwet

- art. 13b noemt geen sluiting maar een last onder bestuursdwang, en kent geen maximale duur. Art. 174a Gemeentewet noemt sluiting wel. APV 2:28b en 2:41 ("krachtens artikel 13b gesloten") veronderstellen dat de last sluiting inhoudt.
- APV 2:28b lid 2 onder e telt elke sluiting op grond van art. 13b mee, ook van een inrichting waar de exploitant niets met de drugs te maken had; de wet vraagt voor de sluiting geen verwijtbaarheid.

## Politiewet 2012 en historische Politiewet 1993

- APV 6:2 maakt ook technisch en administratief personeel van de politie toezichthouder; de tekst beperkt de groep niet tot ambtenaren met een politietaak. De rijksrecherche en de Koninklijke marechaussee vallen erbuiten.

## Regeling aanwijzing consumentenvuurwerk

- Alle aangewezen soorten zijn van categorie F1 of F2 (`art2_aangewezen_f1OfF2`). Losse Romeinse kaarsen (`art2_losseRomeinseKaars`), losse enkelschotsbuizen, vuurpijlen en knalvuurwerk staan niet als artikel in de bijlagen.

## Regeling kabelvliegers en kleine ballons

- Het Rijk staat het oplaten van sfeerballons onder voorwaarden toe (geen metaal, valscherm, procedure vanaf 1000 stuks); APV 4:9b verbiedt het geheel. De regeling dient de veiligheid van het luchtverkeer (grondslag: Besluit luchtverkeer 2014). APV 4:9b wijkt niet uitdrukkelijk voor deze regeling.

## Regeling optische en geluidssignalen 2009

- APV 5:33 vraagt alleen of de dienst is aangewezen, niet of zij een dringende taak vervult. Een weginspecteur van Rijkswaterstaat mag dus ook zonder spoed het natuurgebied in.

## Scheepvaartverkeerswet

- APV 5:24 noemt "de Scheepvaartverkeerswet" zonder "bij of krachtens", anders dan bij de Telecommunicatiewet. Verkeersbesluiten en reglementen krachtens de wet vallen er letterlijk niet onder, behalve het BPR.

## Verklaring betalingsgedrag nakoming fiscale verplichtingen

- De APV vraagt niet om een schone verklaring; ook een voorbehoudsverklaring voldoet.

## Verordening nautisch beheer Zuid-Holland 2022

- De verordening regelt schepen en bedieningstijden, maar geen ijs. De verwijzing in APV 2:23 lid 2 heeft daardoor geen gevolg (`art6_art7_geen_ijs`).

## Vreemdelingenwet 2000

- 3:7 lid 1 g en 3:14 lid 1 b noemen alleen deze wet, niet de Wav. De wet kent geen algemeen arbeidsverbod; "werken in strijd met" is gelezen als werken buiten de beperking van de vergunning (invoer per geval).

## Vrijstellingenbesluit Winkeltijdenwet

- Een inrichting die nevenactiviteit is van een vrijgestelde winkel (apotheek, benzinestation, stationswinkel) heeft door APV 2:29 lid 7 geen sluitingstijd.

## Vuurwerkbesluit

- De APV regelt consumentenvuurwerk sinds 19 december 2026 niet meer: 2:71 tot en met 2:73 zijn vervallen. Verkoop en afsteken staan alleen nog in de Wet milieubeheer (art. 9.2.2.1a) en het besluit.
- Vuurwerk van F1 mag het hele jaar worden verkocht en afgestoken. Het besluit voorziet daar niet in het geluid, zodat APV 4:6 aanvult (`f1_nietVoorzien`).

## Waterschapsverordening Hollandse Delta

- Bijenkasten in de berm (APV 2:64) vallen onder "dieren hebben" in art. 5.46 lid 4. Gekoppeld in `APVNissewaard2020.H2.art2_64_lid4_wegregels`.
- Bevinding (`APVNissewaard2020.Beperkingengebiedactiviteit.regelsRijkOfProvincie`: telt niet mee): APV 5:6 lid 3 en 5:20 lid 1 noemen de waterschapsverordening niet, hoewel art. 5.6 lid 6 standplaatsen langs waterschapswegen vergunningplichtig maakt. APV 5:20 wijkt daar alleen als de verordening telt als regel "krachtens de Omgevingswet". Vraag dit na bij de gemeente.

## Wegenwet

- APV 2:11 geldt voor de feitelijk openstaande weg (APV 1:1, Wvw 1994), de Wegenwet alleen voor de juridisch openbare weg (`voorziet_alleenOpenbaar`). Op een feitelijk openstaande particuliere weg geldt dus alleen de APV; daar bestaat ook geen duldplicht (`art14_alleenOpenbaar`, ABRvS 22 november 2017, ECLI:NL:RVS:2017:3221).

## Wet arbeid vreemdelingen

- Bevinding bij APV 3:7 lid 1 i: de Wav kent zelf alleen een bestuurlijke boete (art. 18 en 19d, `art18_voorziet`). De APV telt rechterlijke uitspraken en strafbeschikkingen, dus een gewone Wav-boete telt niet. Of een andere wet overtreding van de Wav strafbaar stelt, is niet onderzocht.

## Wet op de economische delicten

- art. 1a noemt geen gemeentelijke verordening. Het geldt voor APV 2:10 lid 2 d, 2:11 en 2:12 alleen voor zover de vergunning een omgevingsvergunning is.
- APV 6:1 lid 3 noemt 2:11 lid 2. Dat lid is een uitzondering en bevat geen verbod; het verbod staat in 2:11 lid 1.

## Wet luchtvaart

- Een ballon die opstijgt, voldoet aan alle natuurkundige elementen van de definitie; alleen het woord "toestel" kan een feestballon erbuiten houden (`art1_1_ballon_alleenToestel`). De [Regeling kabelvliegers en kleine ballons](../../../Rijk/RegelingKabelvliegersEnKleineBallons/README.md) behandelt kleine ballons als luchtvaartuigen. In die uitleg heft lid 3 het verbod van APV 4:9b lid 1 volledig op. Een zinvolle lezing van lid 3 is: bemande luchtvaartuigen, zoals een luchtballon.

## Wet milieubeheer

- De APV noemt bij "inrichting" geen lid. Art. 1.1 lid 1 omvat iedere bedrijfsmatige bedrijvigheid binnen een begrenzing, lid 4 alleen aangewezen categorieën. Een bed and breakfast voor zes personen valt onder lid 1, niet onder lid 4 (`lid1_lid4_verschillen`). Koppelpunt is lid 4, het begrip van het Activiteitenbesluit.
- Beide teksten bevatten geen regel over openings- of sluitingstijden, carbid of het innemen van ligplaatsen (gezocht op die woorden). De uitzonderingen in APV 2:29 lid 9, 2:73a, 2:73b en 5:25 werken voor deze wet dus alleen als het om afvalstoffen gaat (`geenAfvalstof_voorzietNiet`). Regels *krachtens* de wet zijn daarbij niet uitputtend nagegaan.

## Wet op de kansspelen

- De wet definieert "kansspel" niet als los begrip. APV 2:24 lid 1 d is gelezen als de gelegenheid van art. 1 lid 1 a.
- APV 2:39 heeft door lid 2 alleen nog betekenis voor spelen waarin deelnemers overwegende invloed hebben en die geen speelautomaat zijn (`behendigheidsspel_nietVoorzien`).
- APV 2:40 zegt niets over een inrichting zonder rechtmatig horecabedrijf met alcohol; die is hoog- noch laagdrempelig (`art30_geenVanBeide`). Daar geldt het verbod van art. 30b.

## Wet op de lijkbezorging

- art. 66a regelt alleen as in een asbus. As die een nabestaande op andere wijze geborgen krijgt (art. 58 lid 3) valt buiten art. 66a, en 5:36 lid 3 APV (nabestaande die zorg draagt voor de asbus) past er niet op.

## Wet vervoer gevaarlijke stoffen

- De wet geldt alleen voor vervoer met een vervoermiddel. Wie carbid te voet, op de fiets of op een bromfiets bij zich heeft, valt onder APV 2:73b; wie het in een auto vervoert niet (`carbid_vervoermiddel`). De APV-regel wijkt dus juist waar de hoeveelheden het grootst zijn.

## Wet wapens en munitie

- Categorie IV onder 7° vangt elk voorwerp dat naar omstandigheden voor letsel of dreiging bestemd is. APV 2:50a heeft daardoor alleen betekenis voor messen en voorwerpen waarbij dat niet kan worden aangenomen (`art2_keukenmes`, `art2_anderVoorwerp`).
- APV 2:50a lid 2 (ingepakt, niet voor dadelijk gebruik gereed) volgt het onderscheid tussen dragen en vervoeren in art. 1 onder 9° en 10° (`art1_dragenOfVervoer`).

## Wetboek van Strafrecht

- Opzettelijke schade aan een gemeentelijk waterstaatswerk valt vrijwel altijd onder art. 350 of 351. APV 5:28 houdt dan vooral betekenis voor schade door onachtzaamheid en voor veranderingen zonder schade.

## Wetboek van Strafvordering

- Een strafbeschikking kent geen vrijheidsstraf. Zij kan daarom APV 3:7 lid 1 onder h niet vervullen, onder i wel.
