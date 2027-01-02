# Bevindingen: Burgerlijk Wetboek

- Het BW definieert "zakelijk recht" en "persoonlijk recht" niet. De indeling in `Recht.soort` is een interpretatie; alleen erfpacht (5:85) en opstal (5:101) noemt de wet zelf zakelijk recht.
- Pand- en hypotheekhouder en de gerechtigde tot een erfdienstbaarheid zijn wel zakelijk gerechtigd, maar hebben geen zeggenschap over de zaak en zijn dus geen rechthebbende (`hypotheekhouder_geenZeggenschap`).

## Verwijzingen naar het oude asielrecht

- **1:241 lid 6, 1:256 lid 1 en 1:302 lid 2 noemen een vergunning die niet meer bestaat.** Zij spreken van een "verblijfsvergunning voor bepaalde tijd als bedoeld in artikel 28 van de
  Vreemdelingenwet 2000". Sinds 12 juni 2026 heet die "verblijfsvergunning asiel" en heeft zij geen einddatum. Wij lezen de verwijzing als een naar art. 28 zoals het nu luidt (`Samenhang/Asielkind.lean`).
- **10:17 lid 1 verwijst nog naar art. 33 Vreemdelingenwet 2000**, dat op 12 juni 2026 is vervallen. Voor vergunningen van vóór die dag houdt de verwijzing betekenis (Stb. 2026, 127, art. IX lid 2). De
  verwijzing staat in `Verwijzingen.lean`; de regel van 10:17 lid 1 (`Boek10/Algemeen.lean`) telt de oude vergunning van art. 33 mee als `asielOnbepaald`.

## Boek 1

Vetgedrukt is de bevinding; tussen haakjes staat de stelling die haar laat zien.

### Naam en burgerlijke stand

- **1:5 lid 2 en lid 5 geven bij zwijgen een andere uitkomst** (`art1_5_zwijgen`). Lid 6 schrijft "geregistreerde parnter".
- **Een kind van zestien kiest zijn naam zelf als twee mensen het adopteren, maar volgens de letter niet als één persoon dat doet** (1:5 lid 7, `art1_5_lid7_eenAdoptant`). Lid 3 regelt adoptie door één persoon sinds 1 juli 2025, maar lid 7 spreekt nog van "beide ouders".
- **1:18b lid 1 onder c verwijst naar 1:18 lid 4, dat niet in werking is.** Is de ambtenaar zelf partij, dan hoeft hij dat volgens 1:18a lid 5 en 1:18c niet te melden.
- **"De derde dag" van 1:19e lid 7 schuift door de Algemene termijnenwet op** (`art1_19e_donderdag`). In lid 9 zijn d en e verkeerd gesplitst. 1:19g lid 2 schrijft "voertuig" waar 1:19a "vaartuig" heeft.
- **De nietigverklaring van een huwelijk wordt na drie maanden als latere vermelding toegevoegd, ook als de uitspraak nog niet vaststaat** (1:20 lid 1, `art1_20_nietigverklaringZonderGewijsde`). Redactie: "of, of" in 1:20 lid 1 onder a en "de naamskeuze, de erkenning" in 1:20f.
- **Naar de letter van 1:20a lid 1 komt een echtscheiding ook in de geboorteakte, en een nietigverklaring niet** (`art1_20a_echtscheiding`). De uitzondering noemt 1:20 lid 1 onder b, maar niet 1:20 lid 2, terwijl
  1:20a lid 2 beide aan de huwelijksakte toevoegt. Waarschijnlijk is lid 2 vergeten. Lid 3 schrijft "geboortenakten".
- **Een gemeente zonder archivaris kan sinds 1 januari 2027 geen afschrift geven uit een overgebracht register** (1:17b, `art1_17b_zonderArchivaris` en `art1_23b_zonderArchivaris`). Tot dan viel de secretaris in (art. 32
  lid 1 Archiefwet 1995). De Archiefwet 2026 geeft twee jaar om een archivaris aan te wijzen (art. 12.6 lid 2), maar zegt niet wie het werk in die tijd doet.
- **1:17a lid 1 spreekt van een "aangewezen" archiefdienst, art. 6.2 lid 1 Archiefwet 2026 van "voorzien in"**; alleen voor oude archiefbewaarplaatsen kent die wet een aanwijzing (art. 12.4 lid 1).
- **1:25b noemt de buitenlandse akte van geregistreerd partnerschap niet** (`art1_25b_partnerschapOntbreekt`). Tussen de onderdelen van 1:25 lid 1 en van 1:25c lid 1 ontbreekt "of", dat er in 1:25 lid 4 wel staat.
- **Naar de letter van 1:24b lid 1 wordt ook een ontbrekende latere vermelding aangevuld met een nieuwe akte** (`art1_24b_lid1_letterlijk`). 1:24 lid 1 rekent zo'n vermelding tot de aanvulling, maar een latere vermelding hoort bij een bestaande akte (1:20a).

### Huwelijk en geregistreerd partnerschap

- **1:31 spreekt nog van "een man en een vrouw"** (`art1_31_letterlijk`), hoewel 1:30 het huwelijk voor iedereen openstelt.
- **1:53 en 1:57 noemen het ontbreken van toestemming bij curatele (1:37, 1:38) niet** (`art1_57_curateleOntbreekt`). 1:53 lid 1 noemt ook 1:41a niet, 1:57 wel.
- **1:80a lid 4 noemt 1:41a niet** (`art1_80a_lid4_verschil`), en 1:80d verwijst niet naar 1:156 en 1:165.
- **Een asielvergunning telt niet als sterk verblijfsrecht** (1:58, `art1_58_asielvergunning`).
- **Familie kan een huwelijk onder dwang niet stuiten** (1:51).
- 1:49a lid 3 verwijst naar 1:27b, dat over iets anders gaat. 1:62 lid 2 schrijft "de het voornemen".

### Vermogen en scheiding

- **De tweede zin van 1:104 lid 2 voegt niets toe** (`art1_104_lid2_overbodig`).
- **Eén dag huwelijk kan vijf jaar alimentatie schelen** (1:157, `art1_157_eenDag`).
- **1:182 verkort ook de termijn voor een jong kind** (`art1_182_kind`): was er tijdens de scheiding van tafel en bed al alimentatie, dan eindigt zij na de ontbinding voordat het jongste kind twaalf is.
- **1:133 lid 2 noemt de goederen die voor een erfenis in de plaats zijn gekomen, 1:134 niet** (`art1_133_134_herkomst`).

### Afstamming en adoptie

- **Bij ontkenning van het moederschap ontbreekt de uitzondering voor bedrog die bij het vaderschap wel bestaat, en het kind heeft een andere termijn** (1:200 en 1:202a, `art1_202a_verschil`, `art1_202a_kindtermijn`).
- **Een erkenning zonder de toestemming van 1:204 lid 5 is niet nietig** (`art1_204_lid5_nietNietig`).
- **Weigert een vader die de enige ouder is, dan kan de rechtbank zijn toestemming voor de erkenning niet vervangen.** 1:204 lid 1 onder c eist toestemming "van de moeder of de vader", maar lid 3 en 4 noemen
  alleen die van de moeder en het kind (`art1_204_vaderWeigert`).
- **De vrijstelling van 1:228 lid 3 geldt alleen voor twee vrouwen.** Er staat "binnen de relatie van de moeder met een levensgezel van gelijk geslacht", dus een man die het kind van zijn partner adopteert, moet het
  eerst een jaar verzorgen, ook als die partner een man is (`art1_228_lid3_ongelijk`).
- **Een geadopteerde kan de adoptie alleen van twee tot en met vijf jaar na zijn meerderjarigheid laten herroepen** (1:231 lid 2, `art1_231_venster`). Voor wie op zijn achttiende meerderjarig wordt, is dat van de
  twintigste tot en met de drieëntwintigste verjaardag; na een meerderjarigverklaring (1:253ha) ligt het vroeger.

### Gezag en kinderbescherming

- **Is een baby zonder toestemming als pleegkind opgenomen, dan kan de kinderrechter daarom alleen ingrijpen tot het kind zes maanden is** (1:241 lid 3, `art1_241_uitgezeten`). Een maatregel van daarvoor loopt
  door, en is ingrijpen dringend nodig, dan kan het ook later nog (lid 2).
- **1:243 noemt adoptie in lid 4 maar niet in lid 1** (`art1_243_adoptie`).
- **Erkenning met vervangende toestemming en gerechtelijke vaststelling geven niet vanzelf gezag** (1:251b, `art1_251b_vervangend`, `art1_251b_vaststelling`).
- **1:253ha geldt alleen voor een vrouw** (`art1_253ha_alleenVrouw`).
- **1:253n noemt gezamenlijk gezag dat de rechter op grond van 1:253c of 1:253d gaf niet.** Het lid somt 1:251 lid 2, 1:251b lid 1, 1:252 lid 1, 1:253q lid 5 en 1:277 lid 1 op, en 1:253o gaat alleen over een ouder die
  alleen met het gezag is belast. Langs welke weg een van de ouders zulk gezamenlijk gezag kan laten eindigen, zegt de tekst dus niet (`art1_253n_253cOntbreekt`).
- **1:262 lid 1 verwijst naar 1:255 lid 5; bedoeld is lid 4.**
- **Beslist de gecertificeerde instelling te laat, dan heeft de ouder een dag minder om naar de kinderrechter te gaan.** Na een aanwijzing beginnen de twee weken "met ingang van de dag na die waarop de beslissing is
  verzonden of uitgereikt" (1:264 lid 3), na een te late beslissing "met ingang van de dag waarop" (1:265 lid 4, `art1_265_lid4_dagEerder`).
- **Een kind kan zijn eigen ondertoezichtstelling niet vragen, maar sommige verzoekers kunnen haar wel laten beginnen en niet laten eindigen** (`art1_255_kindNietZelf`, `art1_261_eenrichting`).
- Redactie: 1:267 en 1:267a ("het noodzakelijk is", "kan ... te stellen"), 1:253 lid 1 ("partnerschap aangegaan") en 1:253q lid 4 ("een rechtspersoon een daartoe").

### Voogdij en omgang

- **1:328 onder b en 1:302 lid 4 verwijzen naar het vervallen 1:305** (`art1_328_verschil`); 1:335 noemt "artikel 327, eerste lid", maar 1:327 heeft geen leden.
- **1:336a lid 2 legt de drempel omgekeerd aan 1:253s** (`art1_336a_omgekeerd`).
- **1:331a en 1:332a noemen geen grond** voor de maatregel.
- **1:377e geeft een ouder een jaar na de ontzegging van omgang een nieuwe kans zonder nieuwe feiten, een grootouder nooit** (`art1_377e_grootouder`, `art1_377e_doding`).

### Curatele, bewind en mentorschap

- **1:386 lid 4 is niet aangepast aan de wijziging van 2015**: het noemt nog de "ontzetting" van de voogd en "artikel 327 lid 1 onder b".
- **1:432 lid 2 herhaalt de uitzondering voor een verwachte achteruitgang niet, 1:451 lid 2 wel.** Lid 1 zegt "uitsluitend", dus de uitkomst is gelijk (`beschermingsverzoek_verwacht`).
- **Aanverwanten kunnen geen van de drie maatregelen vragen** (`beschermingsverzoek_familie`).
- **Een failliete zoon kan mentor zijn, geen bewindvoerder, en curator alleen naast iemand die het geld beheert** (`benoeming_faillieteZoon`).
- **Komt een bewindvoerder zelf onder mentorschap, dan blijft hij in functie**, al had hij zo niet benoemd mogen worden (`art1_448_mentorschap`).
- **Tussen de uitspraak en de start van de curator is de betrokkene al onbekwaam zonder dat de curator iets mag**, tenzij er een provisionele bewindvoerder is (`art1_383_gat`).
- **Een mentorschap staat niet in het openbare register van 1:391** (`art1_391_mentor`), terwijl een rechtshandeling vernietigbaar is tegenover wie het had behoren te kennen (1:457).
- **1:385 noemt de dood van de curator niet als einde van zijn taak**, terwijl het 1:448 lid 3 over zijn erfgenamen wel van toepassing verklaart (`nazorg_overlijden`).
- **1:433 lid 2 noemt de bewindvoerder niet bij wie een goed uit het bewind kan laten ontslaan**, 1:449 lid 2 wel bij de opheffing van het hele bewind (`art1_433_auto`).
- **1:447 lid 2 spreekt van "twee of meer bewindvoerders", maar volgens 1:437 lid 1 kunnen er hooguit twee zijn** (`tweeBeschermers`).
- **1:452 lid 8 verwijst voor de verklaringen en het verslag twee keer naar "het zevende lid", onderdelen a tot en met c**; zij staan in lid 8 zelf (`stukNodig_eerder`).
- **De uitzondering voor geld en de regel voor giften van 1:345 ontbreken in 1:441 lid 2.**

### Vermissing

- **1:423 lid 3 bevrijdt na twintig jaar ook wie wist dat de vermiste leefde** (`art1_423_kwadeTrouw`).
- **1:430 lid 2 noemt de plichten van erfgenamen in 1:418–1:421 niet**, zodat zij na een verklaring van overlijden geen zekerheid hoeven te stellen. 1:427 spreekt nog van "de kunne".

## Boek 2

- **Een vereniging kan nog altijd geen toezichthoudende bestuurders hebben, een nv al wel** (2:44a, `art2_44a_nogNiet`): het artikel staat sinds 2020 klaar zonder ingangsdatum.
- **Bij de vereniging mag een uitvoerende bestuurder straks meebeslissen over de accountant, bij de nv niet** (2:44a lid 4 en 2:129a lid 2, `art2_44a_accountant`).
- **Een cv waarvan een dochterbedrijf beherend vennoot is, telt bij de nv mee en bij de coöperatie niet** (2:63a onder b en 2:152 onder b, `afhankelijk_viaVennoot`). Een reden voor het verschil geeft de tekst niet.
- **2:63j lid 1 onder f vraagt goedkeuring voor investeringen "gelijk aan een vierde" van het vermogen; 2:164 zegt "ten minste een vierde".** Letterlijk zou een grotere investering bij de
  coöperatie vrij zijn. Gelezen als "ten minste" (`goedkeuring_kwart`).
- **Met precies de helft van het kapitaal is een maatschappij afhankelijk, maar nog geen dochter** (2:63a en 2:24a, `afhankelijk_geenDochter`).
- **Een nv kan niet in het Fries worden opgericht, een vereniging in Fryslân wel** (2:65 en 2:27 lid 2, `art2_65_fries`).
- **2:82 lid 7 noemt de verkrijging om niet "als bedoeld in lid 5"; die staat in lid 6** (`art2_82_lid7_verkeerdLid`).
- **2:89a lid 2 verwijst naar "98 lid 2 onder b", maar 2:98 lid 2 heeft geen onderdelen** (`art2_89a_tiende`).
- **2:67a en 2:80a noemen "artikel 109L, vierde lid van het Verdrag betreffende de Europese Unie"**, een oud artikelnummer. Of het verdrag wel het juiste is, is niet nagezocht.
- **Een bv kan bij omzetting in een nv een tekort niet dekken met nieuwe stortingen, een coöperatie wel** (2:72 lid 1 en 2, `art2_72_verklaring`).
- **Een notering buiten de EU telt bij inkoop van eigen aandelen mee, maar bij de goedkeuring van een lening aan kopers niet** (2:98 lid 4 en 2:98c lid 5, `art2_98c_garantie`).
- **Aandelen op naam die de nv verboden koopt, blijven van de verkoper; koopt een stroman ze voor haar terwijl zij dat zelf niet mocht, dan zijn ze van de bestuurders** (2:98a lid 1 en 2:98b, `art2_98a_wieBetaalt`).
- **2:94a lid 6 onder a spreekt van "de deskundigenverklaring"; elders in het artikel heet dat de accountantsverklaring.** In 2:94b lid 6 staat voor hetzelfde "de beschrijving en accountantsverklaring".
- **Zwijgen van de minister ontheft een coöperatie van de jaarrekening, een nv niet**: 2:58 lid 5 verwijst naar afdeling 4.1.3.3 Awb, 2:101 lid 7 niet (`art2_58_lid5_ontheffingVanRechtswege`).
- **Art. 29 lid 1 van de Handelsregisterwet noemt het bestuursverbod van 2:20a niet**, terwijl 2:20a lid 3 registratie voorschrijft.
- **De jaarvergadering moet binnen zes maanden, terwijl de jaarrekening uitstel kan krijgen tot tien maanden** (2:108 lid 2 en 2:101 lid 1, `art2_108a_crisis`): dan kunnen twee vergaderingen nodig zijn.
- **Een houder van toonderaandelen kan nooit per e-mail worden opgeroepen**, ook niet als hij dat wil (2:113 lid 4, `art2_113_krant`).
- **2:119 lid 1 en 4 verwijzen voor de beurs-nv naar 2:117aa lid 3 en 6; bedoeld is lid 2 en 6.** Lid 3 gaat over de omstandigheden voor een digitale vergadering, niet over het recht om mee te doen. Tot 2027 stond er 2:117a lid 1 en 4
  (`Verwijzingen.lean`).
- **Een nv met een notering buiten de EU valt bij de registratiedag tussen twee stoelen**: 2:119 lid 1, eerste zin, noemt alleen 2:117a, dat niet voor haar geldt, en de derde zin noemt 2:117aa alleen voor een gereglementeerde markt.
- **2:117a lid 3 noemt de beursoproeping van 2:114 lid 1 onder d, maar geldt voor geen enkele vennootschap die haar moet doen** (`art2_117a_lid3_dodeVerwijzing`): lid 6 zondert die uit.
- **Een bv op de beurs mag aan deelname op afstand een eis stellen die een beurs-nv niet mag stellen** (`art2_227a_beurseisRuimer`): 2:227a lid 6 neemt van 2:117aa alleen lid 2 tot en met 4 over, niet lid 5, en 2:187 noemt 2:117a lid 3
  sinds 2027 niet meer.
- **Een bv met een notering buiten de EU hoeft in de oproeping niet te zeggen hoe je op afstand meedoet** (`art2_223_brief`): 2:227a lid 6 zet lid 1 opzij, en 2:114 geldt voor haar niet.
- **Het bestuur van een vereniging, coöperatie of VvE heeft geen noodbevoegdheid om alleen digitaal te vergaderen, dat van een nv of bv wel** (`art2_53a_lid3_geenNood`, `art2_38_ledenBeslissen`). Bij de VvE is dat niet nodig: daar kiest
  wie bijeenroept (5:127 lid 4).
- **Het overgangsrecht van 2027 noemt de e-mail bij de vereniging (2:41 lid 5) en de bv (2:223 lid 2) niet**, die bij de nv wel (art. IV lid 1 Stb. 2026, 161).
- Redactie: "de degene die toegang heeft" (2:38 lid 7), "kan het bestuur in bepalen dat" (2:227a lid 5) en "welke tot aan de algemene vergadering" (2:113 lid 5).
- **Een elektronische stem vooraf kan bij de nv vanaf 28 dagen voor de vergadering, bij de vereniging vanaf 30; een stem per brief noemt de wet alleen bij de nv** (2:117b en 2:38 lid 8, `art2_117b_brief`).
- **Statuten wijzigen kan bij de nv met een gewone meerderheid, bij de vereniging met twee derde** (2:121 en 2:43, `art2_121_steen`).
- **Benoemt de vergadering een kandidaat-commissaris niet en wijst zij hem ook niet af, dan benoemt bij de nv de raad hem zelf; bij de coöperatie beslist de ondernemingskamer, op verzoek** (2:158 lid 9 en 2:63f lid 8, `art2_158_stilte`).
- **Vraagt alleen de ondernemingsraad om ontslag, dan blijft een geschorste commissaris bij een coöperatie geschorst en bij een nv niet** (2:63i lid 3 en 2:161 lid 3, `schorsingCommissaris_verschil`).
- **Notering van certificaten vraagt bij de nv goedkeuring van de commissarissen en bij de coöperatie niet; notering van aandelen bij de nv wel en bij de bv niet** (2:63j, 2:164 en 2:274 lid 1 onder c, `goedkeuring_notering`, `art2_274_notering`).
- **Bij een quotum rondt de wet naar boven af, bij het versterkte recht van de ondernemingsraad naar beneden** (2:142b lid 2 en 2:158 lid 6, `art2_142b_quotum`, `art2_158_versterktRecht`): van vier zetels zijn er
  twee voor elk geslacht en één voor de ondernemingsraad.
- **Doet een dochter een grote transactie met een verbonden partij, dan is openbaarmaking verplicht maar goedkeuring niet** (2:170, `art2_170_dochter`).
- **Zonder raad en zonder verdeelde taken wijst 2:168 niemand aan voor de interne procedure, terwijl 2:169 lid 3 dan de algemene vergadering noemt** (`art2_170_dochter`).
- **De curator hoeft bij een verkoop volgens 2:138 lid 9 niet te bewijzen wat de wederpartij wist, bij 3:45 wel**; bij een gift hoeft het bij geen van beide (`art2_138_huisWeg`).
- **Wie een buitenlands bestuursverbod verzwijgt, valt naar de letter niet onder de uitsluiting; wie het meldt, wel** (2:175a lid 5 en 6, `art2_175a_zwijgen`).
- **Een schuldeiser hoeft bij omzetting van een bv niet aannemelijk te maken dat hij zorgen heeft, bij kapitaalvermindering van een nv wel** (2:182 en 2:100 lid 3, `art2_182_zorgen`).
- **Bij een beursgenoteerde bv blijft de notaris nodig**: 2:187 noemt 2:86c niet bij de nv-artikelen die dan gelden (`art2_196_notaris`).
- **Een beursgenoteerde bv moet 42 dagen vooraf oproepen, maar op verzoek van houders binnen vier weken kunnen vergaderen**: 2:187 vervangt 2:225 door 2:115 lid 2 en laat 2:220 lid 1 staan.
- **2:224a lid 1 laat een onderwerp ook na de oproeping "op dezelfde wijze" aankondigen, maar 2:224 lid 2 noemt alleen een aankondiging "bij de oproeping"** (`art2_224a_naOproeping`).
- **Een oud certificaat aan toonder legt een nv-aandeel stil, een bv-aandeel alleen als het "in strijd hiermede" is uitgegeven** (2:92b en 2:202, `art2_202_oudCertificaat`).
- **De statuten kunnen een pandhouder altijd het stemrecht onthouden, een vruchtgebruiker die vrij kan verkrijgen niet**, door "de voorgaande twee zinnen" in 2:198 lid 3 en "de vorige zin" in 2:197 lid 3 (`art2_198_tweeZinnen`).
- **Een inkoop waardoor de bv haar schulden niet meer kan betalen, is verboden maar staat niet in de lijst van nietige verkrijgingen** (2:207 lid 2 en 2:207a lid 1, `art2_207_opkopen`).
- **2:207d lid 1 zegt dat een dochter aandelen "slechts anders dan om niet" mag verkrijgen met instemming**, zodat letterlijk niet duidelijk is of een schenking vrij of verboden is; hier gelezen als vrij (`art2_207d_dochter`).
- **Zwijgen van de minister ontheft een stichting van de jaarrekening, een bv niet** (2:300 lid 5 en 2:210 lid 8, `art2_300_lid5_ontheffingVanRechtswege`).
- **Een Europese vennootschap met structuurregime bevrijdt haar dochter-nv van de plicht tot opgaaf, haar dochter-bv niet** (2:153 lid 3 en 2:263 lid 3, `art2_263_europees`).
- **De ondernemingsraad moet bij de nv zijn standpunt over een kandidaat-commissaris kunnen geven, bij de bv alleen de voordracht horen** (2:158 lid 4 en 2:268 lid 5, `art2_268_ondernemingsraad`). 2:268 zegt daarbij twee keer dat de voordracht met redenen wordt omkleed.
- **2:287 regelt de zetel voor als de statuten er geen noemen, terwijl 2:286 lid 4 er een eist** (`art2_287_dakloos`).
- **2:292a lid 1 maakt een uitzondering voor 2:291a lid 1, dat nog niet geldt** (`art2_291a_nogNiet`).
- Redactie: 2:63g lid 3 schrijft "De leden van 10 en 11". 2:37 lid 1 heeft een komma waar een punt hoort ("Het bestuur wordt uit de leden benoemd, De statuten"). 2:276 lid 2 schrijft "ende raad van commissarissen" en "uitéén persoon", lid 4 "Sociaal economische Raad"; 2:178a noemt net als 2:67a "artikel 109L" van het EU-verdrag.

### Geschillenregeling en enquête (titel 8)

- **2:341 lid 1 en 2:341a lid 1 vergeten de beschikking zonder deskundigen.** Zij noemen alleen de "beschikking als bedoeld in artikel 340 lid 1", die na een deskundigenbericht. Zijn er geen deskundigen, dan staat de prijs in de
  beschikking van 2:340 lid 2 (`art2_340_prijsmoment`), en begint naar de letter geen termijn om te leveren. 2:343a lid 1 zegt het wel ruim: de beschikking "waarbij de prijs van de aandelen is bepaald".
- **2:341 lid 3 en 2:343a lid 3 noemen geen begin van de termijn.** Aandelen die niemand heeft aanvaard, vallen terug onder lid 1, met zijn twee weken na de betekening. Die zijn dan al voorbij, want het aanbod staat een maand open.
- Redactie: 2:352 lid 1 "geeft de de raadsheer-commissaris".

## Boek 3

### Goederen, registers en rechtshandelingen

- **Een schuldeiser kan op grond van 3:15j pas bij faillissement of schuldsanering openlegging van de administratie vorderen** (`art3_15j_schuldeiser`).
- **3:21 lid 2 regelt niet wie voorgaat** bij onverenigbare rechten uit stukken die tegelijk zijn aangeboden, op dezelfde dag zijn opgemaakt en niet allebei notarieel zijn (`art3_21_gat`).

### Overdracht, bezit en verjaring

- **3:83 lid 2 laat een beding alleen de overdraagbaarheid uitsluiten, lid 3 gaat ervan uit dat ook de verpandbaarheid kan worden uitgesloten.** Of een verbod op alleen verpanding van een particuliere vordering tegen de pandhouder werkt, zegt lid 2 niet. Hier wel, omdat 3:98 de regels over overdracht van overeenkomstige toepassing verklaart op de vestiging van een beperkt recht (`art3_83_strekking`, `art3_228_beding`).
- **3:89 lid 2 en 3 zeggen niet wat er gebeurt als de leveringsakte de titel of de volmacht niet nauwkeurig vermeldt.** Een gebrek in de voorgeschreven vorm maakt nietig (3:39), maar of deze eisen aan de inhoud vorm zijn, blijft open. Hier is er dan niet geleverd (`art3_89_akte`).
- **3:94 lid 5 en 3:239 lid 5 zeggen niet wat er gebeurt als de mededeling mondeling is.** Volgens 3:39 is een handeling zonder de voorgeschreven vorm nietig, tenzij uit de wet anders voortvloeit; of het hier om meer dan een ordevoorschrift gaat, blijft open. Hier telt een mondelinge mededeling niet (`art3_94_lid5_mondeling`).

### Zekerheid en verhaal

- **De wet regelt niet hoe een retentierecht en kosten tot behoud zich verhouden** (3:284 en 3:292). Hier staan zij gelijk (`art3_292_naastBehoud`).
- **De voorrang kan een kring vormen, en de wet zegt niet hoe dan bij een tekort wordt verdeeld** (`art3_281_kring`). Een reparateur gaat voor een stil pandrecht (3:285 lid 2), dat pandrecht gaat voor een ander voorrecht op de zaak (3:279), en dat voorrecht staat gelijk met dat van de reparateur (3:281 lid 1). Buiten de kring, of als er genoeg is, staat ieders deel wel vast (`art3_277_buitenKring`).
- **3:289 geeft nog voorrang aan heffingen onder het EGKS-verdrag**, dat in 2002 afliep.

### Rechtsvorderingen

- **3:310b begint "op de dag waarop", de zusterbepaling 3:310c op de dag erna** (`art3_310b_eenDag`). 3:310d doet dat alleen voor de termijn van twintig jaar.
- **3:305e zet een Europese eis niet om.** Art. 4 lid 3 onder e van Richtlijn (EU) 2020/1828 eist dat een bevoegde instantie onafhankelijk is van handelaren en financiers en procedures tegen beïnvloeding heeft. Onderdeel f eist dat ook dit blijkt uit de informatie die zij openbaar maakt ("de onder a) tot en met e) genoemde criteria"). Art. 3:305e lid 2 noemt geen van beide (`art3_305e_criteriumE`). Of de algemene maatregel van bestuur van lid 4 dat doet, is niet nagegaan.

### Redactie

- 3:177 lid 1: "van de onder wegens". 3:268 lid 2 verwijst binnen Boek 3 naar "artikel 89 van Boek 3", schrijft "ondershands" en mist een komma in "de hypotheekhouder de hypotheekgever of". 3:305d lid 1 onder c laat de handelaar zelf om rectificatie verzoeken.

## Boek 4

### Wie erft en wat de langstlevende krijgt

- **De vordering van de kinderen groeit niet zolang de wettelijke rente niet boven zes procent komt**, hoe lang de langstlevende ook leeft (4:13 lid 4, `art4_13_geenGroei`).
- **Een betaling aan een kind gaat eerst van de hoofdsom af, bij een gewone schuld eerst van de kosten en dan van de verschenen rente** (4:17 en 6:44 lid 1, `art4_17_andersDan6_44`).
- **Wie alleen mag blijven wonen (4:28), krijgt geen recht op inlichtingen**: 4:39 noemt 4:28 niet (`art4_41_dwingend`).
- **Een stiefouder hoeft de studie van een kind na het overlijden niet te betalen**, omdat 1:395a alleen tijdens het huwelijk geldt; de som ineens van 4:35 vult dat gat (`art4_35_stiefmoeder`).

### Uiterste willen en de legitieme

- **Een testament dat door misbruik van omstandigheden is gemaakt, is niet aantastbaar, een schenking wel** (4:43 lid 1, `art4_43_misbruik`).
- **Bij een vermiste is de termijn om giften in te korten al voorbij voordat iemand het kan vragen.** 4:86 verschuift de termijnen van 4:81 en 4:85 naar de beschikking, maar noemt 4:90 lid 3 niet (`art4_90_vermiste`).
- **De clausule van 4:82 kan een onterfd kind bij insolventie van de langstlevende slechter maken dan de andere kinderen**: 4:13 lid 3 maakt hun vorderingen dan opeisbaar, 4:82 noemt alleen het overlijden. Dat geldt als 4:82 ook dan voorgaat; zie de gekozen lezing in de README (`art4_82_insolventie`).
- **Eén zin in het testament over de reden van een bewind neemt een kind de vrije verwerping af** (4:75, `art4_75_grond`).
- **De uitzonderingen van 4:60 gelden niet voor de voogd, de notaris en de getuige** (`art4_60_bereik`): 4:60 spreekt van "de twee voorgaande artikelen".

### Executeur, bewind en vereffening

- **Een huisarts kan geen testamentair bewindvoerder zijn, maar wel executeur** (4:143 lid 2 en 4:157 lid 2, `art4_143_huisarts`).
- **Een executeur krijgt één keer een procent, een bewindvoerder elk jaar** (4:144 en 4:159, `art4_159_elkJaar`).
- **Schuldeisers kunnen wie het huis door een verblijvingsbeding kreeg niet aanspreken, legitimarissen wel**: 4:128, derde zin, noemt 4:126 lid 2 onder a niet (`art4_128_verblijving`).
- **Eén beneficiair kind dwingt een vereffening af, behalve bij de wettelijke verdeling**: dan telt alleen de keuze van de echtgenoot (4:202 lid 3, `art4_202_moeder`).
- **Benoemde vereffenaars handelen in beginsel ieder alleen, erfgenamen-vereffenaars samen** (4:198 en 4:206 lid 2, `art4_198_omgekeerd`).

### Redactie

- 4:56 lid 1: "datbepaalt" en "in de plaats en de rechten treedt van". 4:194 lid 2 mist de punt aan het eind. 4:106 lid 1 noemt het testamentenregister nog "te 's-Gravenhage".
- Art. 676a onder n van het Wetboek van Burgerlijke Rechtsvordering verwijst naar lid 2 van 4:196, dat niet meer bestaat; zie de bevindingen van dat wetboek.

## Boek 5

- **Wie een niet-kostbare zaak netjes inlevert, wordt nooit eigenaar; wie haar thuis bewaart en aangeeft wel** (5:6 lid 2, `art5_6_paraplu`).
- **De vrijstelling van aangifte kan de vinder de eigendom kosten** (5:12 onder c en 5:6 lid 1, `art5_12_vrijgesteld`): het jaar begint met de aangifte of mededeling, en die is er dan niet. Ligt de zaak bij de gemeente, dan is na een jaar de burgemeester aan zet (5:6 lid 3, `art5_6_vrijgesteldIngeleverd`).
- **5:14 lid 3 geeft twee maatstaven voor de hoofdzaak zonder te zeggen welke voorgaat** (`art5_14_steenEnRing`).
- **Ook een dief kan door zaaksvorming eigenaar worden**: 5:16 lid 2 vraagt geen goede trouw (`art5_16_beeld`).
- **5:28 lid 2 zegt "aan wie het onderhoud is overgenomen"; bedoeld is "van wie".** Alleen dan sluit het aan op 5:27 lid 2 (`art5_27_en_28`).
- **Een grensvastlegging bindt de werkelijke eigenaar ook als de tegenpartij wist dat de ingeschrevene het niet was** (5:30 lid 2, `art5_30_schijneigenaar`).
- **De pachter die er bij de inschrijving al was, mag een afwijkende grensakte negeren, maar niemand hoeft hem erover in te lichten** (5:31 lid 2 en 3, `art5_31_pachter`).
- **Bij verordening kan van de waterregels worden afgeweken, maar niet van de functies van openbaar water en niet van het verbod op andere hinder** (5:41, `art5_40_functie`, `art5_41_lawaaiEnWater`).
- **Een gaashek is geen muur**: tegen een heester die te dicht op de grens staat, kan de buurman zich achter gaas wel verzetten en achter een even hoge schutting niet (5:42 lid 3 en 5:43, `art5_42_schutting`).
- **Een noodweg wordt nooit blijvend, hoe lang hij er ook ligt; een pad zonder recht kan dat door verjaring wel worden** (5:57 lid 5 en 5:72, `art5_57_nieuweStraat`).
- **In een aaneengebouwd gedeelte raakt iemand zijn deel van een mandelige heg alleen samen met zijn erf kwijt** (5:63 lid 1 en 5:66 lid 3, `art5_66_heg`).
- **De verkrijger is bij erfpacht vijf jaar, bij een erfdienstbaarheid twee jaar aansprakelijk voor oude schulden** (5:77 en 5:92, `art5_92_oudeCanon`).
- **Een ongebruikte erfdienstbaarheid verdwijnt niet vanzelf en de rechter kan haar onder 5:79 alleen opheffen, niet wijzigen** (`art5_79_ongebruikt`).
- **Wat een erfpachter voor de grond bedingt blijft na zijn recht bestaan, wat hij ten laste ervan verleent niet** (5:84 lid 2 en 3, `art5_84_erfpachter`).
- **Zegt de eigenaar op wegens tekortschieten, dan moet de bank dat binnen acht dagen horen; zegt de erfpachter op, dan hoeft niemand haar iets te vertellen**, terwijl haar hypotheek in beide gevallen vervalt (5:87 en 3:81, `art5_87_bankOngeweten`).
- **Een erfpachter wacht vijfentwintig jaar op wijziging wegens onvoorziene omstandigheden, de eigenaar van een dienend erf niets** (5:97 en 5:78, `art5_97_wachten`).
- **Is een erfpacht na haar tijd doorgelopen, dan kan de eigenaar haar zonder reden opzeggen; daarvoor kan hij dat alleen als de wet of de akte het toestaat** (5:87 en 5:98 lid 1, `art5_98_verlengdOpzeggen`).
- **Buitengewone herstellingen hoeft niemand te doen** (5:96, `art5_96_fundering`), net als bij vruchtgebruik.
- **5:104 lid 2 noemt 5:89, 5:90 en 5:96 niet**: voor opstal regelt de wet vruchten, bestemming en lasten niet, ook niet als het recht zelfstandig is. 5:99 en 5:100 gelden via 5:105 lid 3 bij elk opstalrecht.
- **Een bruiklener kan geen opstalrecht krijgen dat van de bruikleen afhangt** (5:101 lid 2, `art5_101_huurderschuur`).
- **De afkorting "VvE" voldoet naar de letter niet**: 5:112 lid 2 schrijft "V. v. E." voor (`art5_112_afkorting`).
- **5:113 lid 6 noemt lid 5 niet**: de lening van 5:126 lid 4 is een schuld van de vereniging, en daarover gaat lid 5, maar lid 6 maakt haar alleen "voor de toepassing van de leden 2 en 3" deelbaar.
- **Wie een appartement koopt in een pand met een oude hypotheek, kan zijn appartement verliezen voor de hele schuld** (5:114 lid 1, `art5_114_ontwikkelaar`): rustte zij bij de splitsing op het hele pand, dan rust zij daarna "op elk der appartementsrechten voor de gehele schuld". De koper wordt zelf geen schuldenaar.
- **Een wanbetaler kan de andere bewoners hun erfpacht niet kosten** (5:116, `art5_116_wanbetaler`).
- **Bij opheffing van de splitsing is het hoofdverblijf van een huurder niet beschermd, na vruchtgebruik en erfpacht wel** (5:120 lid 4, 3:217 lid 5 en 5:94 lid 4, `art5_120_bewoner`).
- **Een reglementsbepaling geldt meteen voor een nieuwe huurder, een gebruiksregel van de vergadering pas na zijn instemming** (5:120 en 5:128, `art5_128_fietsen`).
- **5:124 lid 2 zondert 2:19 uit, maar 2:19a niet**, zodat onduidelijk is of de Kamer van Koophandel een vereniging van eigenaars kan ontbinden (`art5_124_nietOntbinden`).
- **Een besluit in strijd met het splitsingsreglement is nietig, in strijd met een ander reglement vernietigbaar** (5:129, `art5_129_huisregels`). Voor vernietiging is er een maand, bij een gewone vereniging een jaar (5:130, `art5_130_maand`).
- **Een eigenaar heeft drie maanden om een aktewijziging aan te vechten, ook als hij er niets van weet; een vergeten bank een jaar vanaf bekendheid** (5:140b en 5:141, `art5_140b_thuisblijver`). Te laat is het pas als de ander zich op verjaring beroept (3:322 lid 1, `art5_140b_lid2_nietVanzelf`).
- **Vier vijfde kan de akte wijzigen maar de splitsing niet opheffen** (5:143 lid 2, `art5_143_vierVijfde`).
- **5:147 lid 4 sluit de heropening van 2:23c lid 1 uit maar laat de verlenging van de verjaring in lid 2 staan**, die zonder heropening geen doel heeft (`art5_147_heropening`).
- Redactie: 5:126 lid 2 onder b schrijft "0,5% procent". 5:81 lid 2 mist een lidwoord ("Rust op een der erven beperkt recht").

## Boek 6

- **Bij een vertraging buiten schuld kan de schuldeiser naar de letter niet ontbinden en krijgt hij geen schadevergoeding, zolang nakomen mogelijk blijft** (6:81 en 6:265 lid 2, `art6_265_vertragingBuitenSchuld`). Ontbinden vereist geen schuld, maar bij een prestatie die nog kan wel verzuim, en verzuim vereist toerekening. Nakoming vorderen kan hij wel, en opschorten ook zodra de leverdag voorbij is (6:262). Ontbinden kan pas als nakomen (tijdelijk) onmogelijk is of het tekort al vaststaat.
- **6:61 zegt niet of het verzuim van de schuldenaar herleeft** als de schuldeiser zelf niet meer in verzuim is (`Schuldeisersverzuim.laatVerzuimToe`).
- **De Awb kent bij verzuim geen beroep op overmacht, het BW wel** (Awb 4:97 en 6:81, `Awb.art4_97_overmacht`).

### Schadevergoeding, geldschulden en verrekening

- **De levensgezel ontbreekt bij de nagedachtenis van een overledene** (6:106 onder c), maar staat wel bij affectieschade (6:108 lid 4) (`art6_106_nagedachtenis`).
- **Bij letsel hoeft de nauwe band van "een andere persoon" niet al te bestaan ten tijde van de gebeurtenis, bij overlijden wel** (6:107 lid 2 onder g en 6:108 lid 4 onder g, `naaste_bandNaGebeurtenis`). Bij alle andere naasten noemen beide artikelen dat tijdstip.
- **6:96 lid 5 BW en art. 241 Rv zeggen niet hetzelfde over incassokosten in een proces.** Volgens het BW mist art. 241, eerste volzin, Rv toepassing "in dit geval": bij een natuurlijk persoon buiten beroep of bedrijf. Art. 241, tweede volzin, Rv zondert "kosten als bedoeld in artikel 96, vijfde lid" uit zonder die beperking. Bij een bedrijf scheelt dat de hele vergoeding (`teVergoedenSchade_proces`); wij volgen het BW.
- **De wet zegt niet in welke volgorde voordeel, eigen schuld, maximum en matiging van een schadevergoeding afgaan**, terwijl de uitkomst daarvan afhangt (6:100–6:110, `Schadebegroting.volgorde`).
- **Tussen bedrijven geldt een lagere afgesproken rente, tegenover een overheid niet** (6:119a lid 9 "een andere", 6:119b lid 8 "een hogere", `art6_119b_lageRente`). Anders dan bij de gewone rente van 6:119 lid 3.
- **6:130 zegt niet wat er bij een stille cessie geldt** voor een tegenvordering die opkomt tussen de overgang en de mededeling. Tot de mededeling beschermt 3:94 lid 3 de schuldenaar. Verrekent hij pas daarna, dan is hij naar de letter te laat, al kon hij niets weten toen zij opkwam (`art6_130_stilleCessie`).
- **De vijf jaar van 6:140 lid 4 beginnen anders dan bij andere vorderingen**: "na de dag, volgende op die waarop", zonder "de aanvang van", dat in 3:307 lid 1 wel staat. Naar de letter duurt de termijn een dag langer (`art6_140_lid4_verjaring`).
- **6:120 lid 2 begint een halfjaar met de voet van vóór dat halfjaar**, zodat een renteverlaging tot zes maanden later pas doorwerkt (`art6_120_lid2_halfjaar`).

### Overgang van vorderingen en schulden

- **6:157 lid 4 spreekt van "bedongen rechten en boeten"**; bedoeld is waarschijnlijk "renten", zoals in 6:142 lid 2.
- **Wie een contract overneemt, krijgt ook de achterstand; wie een schuld overneemt de verschenen rente niet** (6:159 lid 2 en 6:157 lid 4, `art6_159_achterstand`), tenzij bij de overneming anders is bepaald (6:159 lid 2).
- **Lopende rente gaat bij een cessie helemaal mee, bij subrogatie alleen voor de tijd erna** (6:142 lid 2 en 6:153, `art6_153_verschilMetKoop`).
- **Contractsoverneming vraagt een akte, schuldoverneming niet** (6:155 en 6:159, `art6_159_akte`).

### Onrechtmatige daad en risicoaansprakelijkheid

- **Laat een kind onder de veertien iets na, dan is het zelf niet aansprakelijk (6:164) en de ouder niet op grond van 6:169**: lid 1 van dat artikel gaat alleen over een doen (`art6_169_nalaten`). Een eigen fout van de ouder (6:162) blijft mogelijk.
- **De ouder staat in voor de hond van een jong kind, maar niet voor het huis dat het bezit** (6:183 lid 2 noemt 6:174 niet, `art6_183_kind`).
- **6:175 lid 2, 6:176 lid 5 en 6:197 lid 1 en 2 verwijzen naar afdeling 4 van titel 19 van Boek 8, maar die titel heeft maar twee afdelingen** (`art6_175_lid2_verkeerdeAfdeling`). Bedoeld is afdeling 2, over gevaarlijke stoffen aan boord van een spoorvoertuig (8:1670 en verder).
- **6:176 lid 5 zegt niet duidelijk wie bij een illegale stort volgens 6:175 aansprakelijk is.** De eerste zin bevrijdt de storter alleen als de stort wettelijk is toegelaten; de tweede legt de aansprakelijkheid uit 6:175 zonder die eis bij de exploitant. Hier gaat de tweede zin voor (`art6_176_lid5_illegaal`).
- **6:177 lid 7 geeft de gedupeerde overheidsinformatie "op verzoek van de exploitant"**, terwijl zij ter beschikking komt van de wederpartij, om het verweer van die exploitant te beoordelen. Lid 6 laat de wederpartij zelf vragen.
- **Voor een stortplaats en voor uitstroming uit een mijnbouwwerk houdt de aansprakelijkheid op (na twintig en vijf jaar), voor bodembeweging nooit** (6:176 lid 4 en 6:177 lid 3 en 4, `art6_177_naSluiting`). Beide grenzen gelden alleen na een sluiting volgens de voorschriften.

### Productaansprakelijkheid

- **Het tweede lid van 6:185 is in de officiële tekst genummerd als "1".** Er staan dus twee leden 1, dan 3 en 4. 6:173 lid 2 verwijst naar "artikel 185 lid 2" en bedoelt dit lid.
- **Een zaak valt pas buiten de schade als zij uitsluitend voor het beroep werd gebruikt, gegevens al als zij voor het beroep werden gebruikt** (6:190 onder b 3° en c, `art6_190_gemengdGebruik`).
- **6:189 noemt alleen 6:185 lid 1, en dat gaat over "de marktdeelnemer".** Een distributeur is dat ook (6:184a lid 1 onder r). Een onlineplatform dat volgens 6:187 lid 4 aansprakelijk is, is het niet; of het hoofdelijk naast een ander aansprakelijk is, volgt dus niet uit 6:189. 6:102 geeft dan dezelfde uitkomst.
- **Een ouder product valt in 2036 nog onder het oude recht** (Overgangswet 189aa, `art6_185_oudProduct`): beslissend is wanneer dit product in de handel kwam, niet wanneer de schade ontstond.

### Handelspraktijken, mededinging en verhaal

- **6:193c lid 2 vraagt alleen onder b dat de consument anders kan besluiten**, en art. 6 lid 2 van Richtlijn 2005/29/EG in de aanhef voor al deze gevallen, ook verwarring (onder a). Het model volgt de wet (`art6_193b_zonderEffect`).
- **6:193f onder d verwijst naar art. 73 tot en met 75 van de Geneesmiddelenwet, en die zijn vervallen** sinds 10 december 2013 (Stb. 2013, 407). Er is dus geen informatie die dit onderdeel essentieel maakt (`art6_193f_perOnderdeel`).
- **6:193g onder f zet de bedoeling op de verkeerde plaats.** "Met de bedoeling een ander product aan te prijzen" staat in de wet alleen onder 3°. In Richtlijn 2005/29/EG, bijlage I punt 6, geldt de zin voor alle drie de gevallen. Naar de letter van de wet is weigeren te tonen of te leveren dus altijd misleidend; het model volgt de richtlijn (`art6_193g_beideEisen`).
- **6:193g onder ab verbiedt letterlijk ook goede keurmerken.** Het keurmerk mag niet als het "niet op een certificeringsregeling is gebaseerd of niet door overheidsinstanties is ingesteld". Zo gelezen moet het allebei zijn. Bedoeld lijkt dat één van beide genoeg is (`art6_193g_keurmerk`).
- **6:193k geeft dezelfde verordening twee datums**: Verordening (EG) nr. 1/2003 is onder a "van 16 december 2002" en onder c "van 16 december 2003". Beide keren staat er PbEG 2003, L 1; bedoeld is 2002.
- **Een kleine kartelpartij is van haar eigen leveranciers af, een verklikker niet** (6:193m lid 2 noemt "directe en indirecte afnemers", lid 4 ook leveranciers; `art6_193m_leverancier`). Kreeg een kleine kartelpartij zelf immuniteit, dan is zij naar de letter ook van haar leveranciers af (`art6_193m_kleineVerklikker`).
- **Gerichte misleiding tussen bedrijven valt alleen onder 6:194 als er iets essentieels ontbreekt of is verborgen** (`art6_194_spookfactuur`): lid 1 vraagt een openbare mededeling, lid 2 en 3 over omissies ook een gerichte.
- **6:194 beschermt in lid 1 een kleinere kring dan lid 2 en 3 noemen**: lid 1 zegt "in de uitoefening van zijn bedrijf", lid 2 en 3 "een beroep, bedrijf of organisatie". Een vereniging zonder bedrijf wordt door een spookfactuur dus wel misleid, maar jegens haar is dat volgens dit artikel niet onrechtmatig (`art6_194_vereniging`). Art. 6:162 blijft over.
- **De "tijdelijke" verhaalsuitsluiting van 6:197 behandelt vergelijkbare risico's verschillend**: een vallende dakpan (6:174) staat op de lijst, een bijtende hond (6:179) niet (`art6_197_lijst`, `art6_197_trap`).
- **6:194 lid 1 onder b spreekt van "de wijze op het tijdstip van vervaardigen"**; bedoeld is waarschijnlijk "de wijze of het tijdstip".
- **6:202 zegt niet wat er gebeurt als de termijn voor goedkeuring voorbijgaat**, anders dan 3:55 lid 2 (`art6_202_zwijgen`).

### Consumentenovereenkomsten

- **Verzwijgt een bank de bedenktijd, dan houdt die nooit op; bij een webwinkel is het na een jaar en veertien dagen voorbij** (6:230x lid 7 en 6:230o lid 2, `art6_230x_eeuwig`). Dat geldt alleen als de bank over het recht zelf zwijgt; vergat zij andere informatie, dan is het ook daar na een jaar en veertien dagen voorbij (`art6_230x_lid7_grens`).
- **6:230w lid 2 neemt 6:230i lid 2 niet over**, zodat de Europese termijnregels bij financiële diensten niet via dit artikel gelden: een bedenktijd die op zondag afloopt, schuift dan niet op (`art6_230w_bewijs`).
- **6:230y lid 2 spreekt van "de in lid 2 bedoelde vergoeding"; die staat in lid 1** (`art6_230y_lid2_verkeerdLid`). Lid 3 trekt "het in lid 2 bedoelde bedrag" af en bedoelt hetzelfde.
- **6:230z lid 7 verbiedt een te duur financieel product of een te dure financiële dienst aan de deur, maar noemt fondsvorming voor een uitvaart niet**, terwijl 6:230w lid 1 die als derde soort naast de andere twee zet (`art6_230z_lid7_deur`).
- **6:230fa onder e omschrijft "handelsdiensten", maar de afdeling gebruikt overal "e-handelsdiensten".**
- **6:230fc lid 2 zegt letterlijk iets anders dan waarschijnlijk is bedoeld**: de eisen gelden "uitsluitend … voor zover" de naleving geen ingrijpende wijziging vereist "of" geen onevenredige last oplevert. Zo gelezen helpt een onevenredige last alleen nooit, terwijl lid 3 dat beroep apart regelt (`art6_230fc_subsidie`).
- **6:230s lid 6 noemt de eigen uitzonderingen niet allemaal**: "noch enige kosten verschuldigd", behalve volgens lid 3 en 6:230r lid 3, terwijl lid 2 de kosten van terugzenden en lid 4 een vergoeding bij de consument legt (`art6_230s_jas`, `art6_230s_schilder`).
- **6:230u verbiedt een aanbod boven de draagkracht alleen buiten de verkoopruimte, en noemt geen gevolg** (`art6_230u_stofzuiger`). Voor een aanbod van ten hoogste € 50 geldt het verbod ook daar niet, omdat 6:230h lid 2 onder a de hele afdeling uitsluit.
- **Ontbreekt de samenvatting voor de bestelknop, dan noemt de wet geen gevolg; ontbreekt de duidelijke knop, dan is het contract vernietigbaar** (6:230v lid 2 en 3, `art6_230v_knop`).
- Redactie: 6:230m lid 1 onder s schrijft "comptabiliteit" voor compatibiliteit.

### Algemene voorwaarden en gevolgen van overeenkomsten

- **6:216 telt de afdelingen niet goed meer**: "deze en de volgende vijf afdelingen" komt door de ingevoegde afdelingen 2a, 2ab en 2b niet verder dan afdeling 3 (algemene voorwaarden). De afdelingen 4 en 5 vallen er naar de letter buiten (`art6_216_telling`). Bedoeld is waarschijnlijk de hele titel.
- **Een algemene maatregel van bestuur kan onderdeel o van 6:237 niet wijzigen** (6:239 lid 1 noemt a tot en met n, `art6_239_grijs`); o is het laatste onderdeel.
- **Wie een beding verboden kreeg dat de wet zelf als onredelijk bezwarend aanmerkt, komt daar niet van af, ook niet bij nieuwe omstandigheden** (6:242 lid 4, `art6_242_zwart`). Dat geldt voor de zwarte lijst, voor strijd met een dwingende wetsbepaling (6:240 lid 1, tweede zin) en voor een beding van 7:6 lid 2.
- **Een kwalitatieve verplichting kan alleen een dulden of niet-doen zijn, een recht van 6:251 van alles** (`art6_252_bouwverbod`, `art6_251_ketel`). Wie de heg moet laten snoeien door de volgende eigenaar, heeft een kettingbeding nodig.
- **Wie een goed kreeg van iemand die niet gebonden was, is ook vrij, al stond het beding toen in het register** (6:252 lid 3 onder c, `art6_252_lid3_eerder`).
- **6:260 lid 4 noemt de woonplaats die is gekozen "overeenkomstig artikel 252 lid 2, eerste zin"; die keuze staat in de tweede zin** (`art6_260_lid4_verkeerdeZin`). De eerste zin gaat over de notariële akte en de inschrijving.

## Boek 7

### Koop en ruil

- **7:22 lid 6 zoekt de grond voor ontbinding in 7:21, waar zij niet staat.** Bedoeld is 7:22 lid 1 en 5 (`art7_22_lid6_geenGrond21`). Art. 16 lid 2 van Richtlijn (EU) 2019/771 wijst naar art. 13, dat hier over 7:21 en 7:22 is verdeeld.
- **Staat alleen een recht van een derde het gebruik in de weg, dan verwijst 7:20 lid 2 naar herstel en vervanging (7:21 lid 1), niet naar prijsvermindering en ontbinding (7:22)** (`art7_20_lid2_alleenHerstel`). Vaak helpt 7:17 lid 2: een zaak die niet normaal is te gebruiken, beantwoordt zelf niet aan de overeenkomst. Art. 9 van Richtlijn (EU) 2019/771 geeft alle rechten van haar art. 13, tenzij het nationale recht al in nietigheid of ontbinding voorziet. Bij digitale inhoud wijst 7:50af lid 2 wel naar het hele 7:50ai.
- **Een consument die een gebrek zag, is naar 7:17 lid 5 te laat en naar 7:18 lid 6 niet**: het tweede eist dat hij de afwijking uitdrukkelijk en apart aanvaardt (`art7_18_lid6_botst`).
- **7:18 lid 3 zegt niet of de verweren a, b en c samen nodig zijn.** Ook 7:50ae lid 3 niet.
- **Een afgesproken leverdag geeft bij consumentenkoop op zichzelf geen verzuim, bij een andere koop in beginsel wel** (7:19a en 6:83 onder a, `art7_19a_trouwjurk`): juist de consument moet nog aanmanen, tenzij de verkoper weigerde te leveren of de termijn of datum essentieel is (7:19a lid 2). Bij een andere koop geldt dat niet als de termijn een andere strekking heeft.
- **7:19a lid 1 noemt niet dat de aanmaning schriftelijk moet zijn; 7:21 lid 6 en 6:82 doen dat wel.**
- **De koper van een huis op een veiling heeft geen bedenktijd, maar mag de koop wel laten inschrijven en hoeft niet vooruit te betalen**: 7:3 lid 1 en 7:26 lid 4 missen de uitzonderingen van 7:2 lid 5 (`art7_26_lid6_verschil`, `art7_3_lid1_inschrijfverbod`).
- **7:6a lid 5 zegt alleen van de verkoper dat een gebrekkig garantiebewijs de garantie niet aantast.** Van de producent zwijgt het, terwijl art. 17 lid 3 van de richtlijn over elke garant gaat.

### Digitale inhoud en digitale diensten

- **Wie na tien goede maanden ontbindt, krijgt naar 7:50aj lid 1 het hele jaar terug.** Art. 16 lid 1 van Richtlijn (EU) 2019/770 laat het deel voor de goede maanden bij de handelaar; die zin is niet overgenomen (`art7_50aj_heleJaar`). 7:50ao lid 3 zegt alleen dat voor de slechte maanden niets is verschuldigd. Of de handelaar over de goede maanden een waardevergoeding kan vragen (6:272, via 7:50ai lid 8), blijft open (`art7_50ao_lid3_geenVordering`).
- **Voor een film op dvd zegt geen van beide titels wanneer zij geleverd moet zijn**: 7:50ab lid 1 onder c sluit 7:50ac en 7:50ah uit, en 7:5a lid 2 onder b sluit de hele kooptitel uit, dus ook 7:9 lid 4 en 7:19a (`art7_50ab_dvd`).
- **7:50ag lid 2 zegt niet hoe lang een consument heeft die het gebrek bij de levering niet kon kennen**: "tenzij" neemt de twee jaar na de levering weg en zet er niets voor in de plaats (`art7_50ag_verborgen`).
- Redactie: 7:50aa onder m noemt voor de AVG "PbEU 1995, L 119"; dat is PbEU 2016, L 119.

### Gebruik in deeltijd

- **De enkele termijn bij timeshare met een ruilsysteem kan de consument een jaar kosten**: naar de letter vallen de verlengingen van 7:50d lid 2 en 3 dan weg (`art7_50h_enkeleTermijn`), en het verbod van vooruitbetaling eindigt dan ook eerder (`art7_50h_enkelVerbod`).
- **Een ruilsysteem mag "een investering" heten, een timeshare niet**: 7:50h slaat 7:50b lid 6 over (`art7_50b_investering`).

### Financiële zekerheid

- **7:54 lid 1 geeft de nemer de bevoegdheid zich effecten toe te eigenen "tenzij anders is bedongen", lid 3 alleen als het wel is bedongen.** Lid 3 gaat voor (`art7_54_toeeigenen`).
- Redactie: 7:51 onder g 2 "financiëlezekerheidsoverkomst".

### Consumentenkrediet en goederenkrediet

- **Titel 2A verwijst naar een ingetrokken richtlijn.** 7:57 lid 1 onder t noemt Richtlijn 2008/48/EG; die is op 20 november 2026 vervangen door Richtlijn (EU) 2023/2225, die lidstaten vanaf die dag moeten toepassen. De tekst die op 9 december 2026 geldt,
  is daar niet op aangepast. Verwijzingen gelden volgens art. 47 van de nieuwe richtlijn als verwijzingen naar haar, en die vraagt andere informatie.
- **De hogere vergoeding bij vervroegd aflossen die 7:68 lid 3 toestaat, verbiedt 7:76 lid 1 naar de letter**: 7:74 onder h zondert alleen de vergoeding van 7:68 lid 2 en 5 uit van de kredietvergoeding (`art7_74_lid3Ontbreekt`).
- **Wie rood staat op verzoek heeft geen recht op een respijtregeling en op bericht over nieuwe voorwaarden**: 7:58 lid 3 en 4 zijn niet aangepast toen 7:61a en 7:70a er in 2025 bij kwamen (`art7_58_lid3_lijst`).
- **Bij precies drie vierde afgelost vervalt het pand op de verzekeringsuitkering wel (7:80 lid 2) maar kan de zaak nog worden opgeëist (7:81 lid 2)** (`art7_81_driekwart`).
- **7:61 lid 7 onder g noemt 7:67 lid 1 een "recht van ontbinding"**; dat lid laat het krediet vanzelf vervallen als de koop is ontbonden.
- Redactie: 7:59 lid 1 "de artikel 193b", lid 2 onder a "niet vermeld"; 7:61 lid 2 onder k "niet-perodieke", onder m "ingeval van betalingsachterstand daarvan"; 7:66 lid 2 een komma te veel na "indien"; 7:70a lid 2 "houdt bij treffen van".

### Huurkoop, woningkrediet, pandbelening en schenking

- **Wie privé leent met een hypotheek op iets anders dan een woning, en niet om grond of een gebouw te krijgen of te houden, heeft geen consumentenbescherming**: titel 2A sluit elke zekerheid op een registergoed uit (7:58 lid 2 onder a), titel 2B afdeling 3 neemt onder a alleen woningen op (7:119 lid 1) (`art7_119_tussenWalEnSchip`). Koopt hij met het krediet zelf een winkelpand, dan geldt de afdeling wel, onder b (`art7_119_winkelpandKopen`).
- **Met een lening die ook voor andere dingen dient, staat een consument er bij goederenkrediet slechter voor dan een bedrijf**: 7:99 geeft een zakelijke koper verhaal op de kredietgever bij elke commerciële eenheid, 7:67 lid 2 een consument alleen bij een krediet dat uitsluitend voor die zaak dient (`art7_99_nietVoorConsument`). Betaalt hij rente noch kosten, dan geldt titel 2A niet en heeft hij geen van beide (`art7_99_renteloos`).
- **7:114 lid 2 laat "de huurovereenkomst" inschrijven; bedoeld is de huurkoopovereenkomst**, zoals in 7:102 lid 1 (`art7_114_lid2_huurovereenkomst`).
- **Een huurkoper is beter beschermd dan een koper**: hij wint ook als hij wist dat het huis al aan een ander was verkocht, en zijn bescherming vervalt niet na zes maanden (7:104 lid 1 tegenover 7:3 lid 3 en 4, `art7_104_failliet`). Of dat verschil is bedoeld, is niet uitgezocht.
- **De verrekening na ontbinding geldt bij goederenkrediet voor beide partijen, bij huurkoop van een huis alleen voor de verkoper** (7:92 lid 1 en 7:108 lid 1, `art7_108_winst`).
- **7:128c lid 2 spreekt van "deze Richtlijn" en "die maatregelen"**; de zin is uit de richtlijn overgenomen. Bedoeld is deze afdeling.
- **Een schenking aan een verpleegkundige die familie is, blijft vernietigbaar; een legaat aan haar niet**: 7:178 mist de uitzonderingen van 4:60 voor familie en voor een passende beloning (`art7_178_verpleegkundige`).
- Redactie: 7:102 lid 1 "in te doen schrijven"; 7:122 lid 2 "in bijlage K van het in artikel 112d Besluit gedragstoezicht … opgenomen model"; 7:136 "de eigendom van de zaak van rechtswege de zaak opnieuw verkrijgt"; 7:176 begint met een kleine l in plaats van een I ("lndien");
  7:187 lid 3 "ls de gift"; 7:188 lid 1 "182 en187".

### Huur: verhuurder, huurder en einde

- **7:211 lid 3 verwijst naar art. 2.9.5 Rv, dat niet bestaat.** Bedoeld is art. 212 Rv: de waarborg mag bij uitwinning de zaak overnemen (`art7_211_dagvaarding`).
- **Zonder opnamestaat draait het vermoeden bij het einde van de huur om**: 7:218 lid 3 neemt aan dat de huurder alles gaaf kreeg, 7:224 lid 2 dat het al zo was (`art7_224_opnamestaat`).
- **De ligplaats ontbreekt bij de minimumbijdrage in de verhuiskosten na renovatie** (7:220 lid 6), maar staat wel in de verder gelijke bepaling bij het einde van de huur (7:275 lid 4).
- **7:215 lid 2 zegt "de verhuurbaarheid … niet schaden, dan wel niet leiden tot een waardedaling"**: naar de letter is een van de twee genoeg, zodat een verandering die de waarde drukt toch moet worden toegestaan (`art7_215_danWel`).
- **7:230a lid 6**: "stelt rechter deze som vast"; er ontbreekt "de".

### Huurprijzen en servicekosten

- **In de vrije sector en bij een ligplaats zegt de wet niet dat de regels over de huurprijs dwingend zijn**: 7:265 staat niet in de lijsten van 7:247 en 7:247a (`art7_265_nietVrij`). Alleen waar een bepaling zelf "nietig" zegt, is het duidelijk.
- **De huurder van een ligplaats heeft geen grens aan zijn waarborgsom, geen toets van de aanvangshuur en geen huurcommissie voor de servicekosten**, terwijl 7:259 er wel geldt (`art7_249_ligplaats`).
- **Een open energierekening met een eigen meter mag niet van de waarborgsom af** (7:261b lid 3 onder b noemt haar niet, `art7_261b_energie`).
- **Via een voorstel kan de huur twee keer binnen twaalf maanden omhoog, via een beding is dat nietig** (7:250 lid 3 en 7:251 lid 1, `art7_250_terugNaarJuli`); 7:251 noemt 7:250 lid 3 niet als uitzondering.
- **Een voorstel zonder de oude of de nieuwe huurprijs voldoet niet aan de wet, maar werkt wel** (7:252 lid 4 noemt onder a en c niet, `art7_252_lid4_gaten`).
- **Warmte met een eigen meter hoort bij de servicekosten**: 7:237 lid 3 noemt bij de eigen meter alleen elektriciteit, gas en water (`art7_237_afschrift`).
- **7:252b lid 1 onder 1° voegt niets toe aan onder 2°**: het norminkomen van de huurtoeslag ligt met de bedragen van 2026 onder de laagste grens van de Uitvoeringswet (`art7_252b_onderdeel1`).
- **Van 2024 tot 2026 wees 7:239 een minister aan die niet over volkshuisvesting ging** (`art7_239_wonen`). Art. 1 Huisvestingswet 2014 noemt nu juist nog de opgeheven Minister van Volkshuisvesting en Ruimtelijke Ordening.
- Redactie: 7:252b lid 1 onder 1° "betrokken genoemde bedrag"; 7:255 lid 1 begint met "De huurprijs van woonruimte … is de huurprijs"; 7:259 lid 2 "uitgesplitstoverzicht".

### Medehuur, opzegging en bedrijfsruimte

- **7:266 lid 4 verwijst naar art. 826 lid 1 onder a Rv; bedoeld is art. 822 lid 1 onder a** (`art7_266_scheiding`). Art. 826 zegt alleen hoe lang die voorziening haar kracht houdt.
- **7:267 lid 1 spreekt van "verzoeken dat de rechter zal bepalen", lid 3 en 7 van een "vordering"** voor dezelfde stap. De vordering van lid 6 is een andere: die om de huur te mogen voortzetten.
- **7:270a noemt 7:267 niet**: wie op verzoek medehuurder was en huurder wordt, hoeft dat niet te melden (`art7_270a_weduwe`).
- **7:271 lid 7 geneest naar de letter ook een opzegging per app** (het noemt lid 4), maar niet een opzegging van een huur voor onbepaalde tijd tegen een verkeerde dag (het noemt lid 3 niet) (`art7_271_lid7_vorm`).
- **7:274 lid 1 onder g verwijst naar art. 5.36 lid 2 Omgevingswet**, over herstel na een termijn; dat een vergunning zelf na een termijn vervalt, staat in lid 1. Of lid 2 een vergissing is, is niet uitgezocht.
- **Kopen van familie telt bij een winkel niet als opvolging, bij een woning wel** (7:296 lid 2 en 7:274 lid 5 onder b, `art7_296_koper`).
- **De bewoner heeft bij ontbinding voor een nieuwe functie een bodem van een of twee jaar huur, de winkelier niet** (7:281 lid 2 en 7:310 lid 2, `art7_310_geenBodem`).
- **Een te late opzegging schuift bij woonruimte door naar de volgende dag, bij bedrijfsruimte niet** (7:271 lid 7; 7:293 zwijgt, `art7_293_dagTeLaat`).
- **7:305 leent zijn grond van art. 13 Woningwet, dat nu alleen over het onderhoudsplan gaat**; isolatie en ketels passen daar slecht bij.
- Redactie: 7:268 lid 2 "in elk zolang" en "duurzame gemeenschappelijk huishouding"; 7:269 lid 2 "een behoorlijk nakoming"; 7:271 lid 4 "in gevolge"; 7:296 lid 4 begint bij onderdeel c; 7:300 lid 1 "de oorspronkelijk duur"; 7:308 lid 3 mist de punt.

### Vaststelling (titel 15)

- **7:908 lid 2 en 3 verwijzen naar de persoon "onder f" van 7:907 lid 2; die staat onder g.** Onder f staat de wijze waarop de vergoeding wordt vastgesteld en kan worden verkregen. De naam en de woonplaats van degene aan wie de mededeling kan worden gedaan, staan onder g. Wij lezen de verwijzing als een naar onder g (`art7_908_lid2_stel` en `art7_908_lid3_stel`, met `verkeerdeVerwijzing`). Letterlijk genomen is er onder f geen persoon om de mededeling aan te richten.
- Redactie: 7:907 lid 8 "op hun rustende verbintenissen"; 7:909 lid 5 "een van dan de in de eerste zin afwijkende wijze van vermindering".

### Pacht (titel 5)

- **Schrijffout in 7:340 lid 2.** Er staat "krachten artikel 351" in plaats van "krachtens". De betekenis verandert niet.
- **7:377 lid 6 verwijst naar het verkeerde lid.** "blijft het bepaalde in het tweede lid van toepassing": lid 5 zet lid 4 opzij, niet lid 2. Bedoeld is lid 4 (`art7_377_lid5_lid6`).
- **Een natuurverplichting op grond van een provincie kan buitensporig zijn, op grond van de Staat niet** (7:388 naast 7:389 lid 2 onder a). Een reservaat kan van elke publiekrechtelijke rechtspersoon zijn, maar onder a staan alleen de Staat en een
  aangewezen natuurorganisatie (`art7_388_389_natuur`).
- **Bij overlijden zegt de titel niets over een klein perceel.** 7:395 sluit 7:366 uit en 7:398 geldt alleen voor 7:396 en 7:397 (`art7_366_erfgenamen`, `art7_398_voortzetten`).
- Redactie: 7:314 "degenen die duurzaam als eigen kind is onderhouden"; 7:319 lid 5 "is toegedeeld heeft gekregen"; 7:354 lid 2 "toestemming van pachter"; 7:373 lid 2 en 7:380 lid 1 onder b "bloed of aanverwant" zonder streepje.

### Arbeidsovereenkomst: loon (titel 10, afdeling 2)

- **7:625 lid 1 verwijst naar art. 628 voor wat de werkgever "mag" verrekenen; bedoeld is art. 632.** Er staat "hetgeen door de werkgever overeenkomstig artikel 628 mag worden verrekend". Art. 7:628 gaat over loon als er niet is gewerkt. Lid 2 en 4
  verminderen het loon wel, met een uitkering en met bespaarde onkosten, maar dat is geen verrekening: het loon zelf is dan lager. Art. 7:632 regelt de verrekening (`art7_625_verrekening`, met `verkeerdeVerwijzing`).
- **7:623 lid 2 noemt geen grens voor loon dat over meer dan een week en minder dan een maand wordt berekend**, zoals loon per vier weken. De grens van een maand geldt bij "een week of korter", die van een kwartaal bij "een maand of langer". Wij houden de
  maand van lid 1 aan (`art7_623_lid2_verlengen`).
- **7:631 lid 3 verwijst nog naar art. 75a WAO**, dat is vervallen (Stb. 2010, 867). Voor wie voor 1 januari 2004 arbeidsongeschikt werd, blijft dat artikel gelden zoals het op 31 december 2003 luidde (art. 91b lid 1 WAO; zie ook art. 91c), dus de verwijzing houdt betekenis voor oude gevallen.
- **7:628b zegt niet of ervan mag worden afgeweken.** Lid 3 verklaart van art. 7:628a alleen "leden 2 tot en met 4 en lid 11" van overeenkomstige toepassing, niet lid 12, dat afwijken ten nadele van de werknemer verbiedt. De artikelen eromheen zeggen het wel (7:628 lid 10, 7:628a lid 12, 7:629 lid 9). Wij lezen het
  als dwingend (`art7_628b_dwang_als628a`).
- Redactie: 7:629 lid 5 "enige wettelijke voorgeschreven verzekering" (7:628 lid 2 heeft "wettelijk"); 7:629 lid 6 "het in het lid 1 bedoelde loon".

### Arbeidsovereenkomst: vakantie en verlof (titel 10, afdeling 3)

- **Wie tijdens zijn vakantie ziek wordt en ermee instemt dat de dagen vakantie blijven, kan ook het minimum kwijtraken; wie eerder ziek wordt niet.** 7:636 lid 1 en 7:637 lid 1 zeggen bij instemming "met dien verstande dat de werknemer ten minste recht houdt op het in artikel 634 bedoelde minimum".
  In 7:638 lid 8, eerste zin, ontbreken die woorden (`art7_637_art7_638_ziek`).
- **De verklaring van 7:641 lid 2 hoeft niet te zeggen welk deel van de vakantie tot het minimum hoort**, alleen "over welk tijdvak" er nog aanspraak is. Voor de afspraak met een nieuwe werkgever (lid 4) hangt daar wel van af hoeveel er ten minste overblijft (`art7_641_lid3_lid4`).
- **Van een dagelijks bestuurder van een waterschap zegt niemand wanneer zijn functie als volledig bezoldigd geldt.** 7:643 lid 3 noemt hem naast gedeputeerden en wethouders, maar de maatregel van bestuur uit de tweede zin gaat alleen over "gedeputeerdenfuncties en wethoudersfuncties" (`art7_643_lid1_lid3`).

### Arbeidsovereenkomst: gelijke behandeling en bedingen (titel 10, afdeling 4 en 5)

- **7:646 lid 13 sluit bij intimidatie lid 2 en 3 uit, maar niet lid 4.** Lid 4 laat bedingen toe die vrouwelijke werknemers bevoordelen. Art. 1a lid 5 van de Wet gelijke behandeling van mannen en vrouwen zet bij intimidatie ook het voorkeursbeleid van
  art. 5 lid 1 van die wet opzij. Wij passen lid 4 niet op intimidatie toe (`art7_646_lid13_letterlijk`).
- **7:650 lid 7 zegt niet duidelijk welk bedrag moet wijzigen.** Er staat eerst "het bedrag van het loon, genoemd in lid 6", terwijl lid 6 zowel het in geld vastgestelde loon als het minimumloon noemt; aan het slot staat "het gewijzigde bedrag van het
  minimumloon". Wij laten een boetebeding dat werkelijk van lid 3, 4 of 5 afwijkt, stilliggen zodra het uurloon niet meer boven het
  minimumloon ligt, welk van de twee ook wijzigde (`art7_650_lid7_schorsing`). Een beding dat aan die leden voldoet, blijft werken (`art7_650_lid7_alleenAfwijking`).
- Redactie: in 7:646 lid 1 ontbreekt een komma in "bij de arbeidsomstandigheden bij de bevordering"; 7:650 lid 3 "Zij mogen", terwijl het om "de bestemming van de boete" gaat.

### Arbeidsovereenkomst: opgave en re-integratie (titel 10, afdeling 6)

- **7:655 lid 3, slot, laat bij een wet in formele zin niet zien wanneer een wijziging niet hoeft te worden opgegeven.** Er staat "tenzij de wijziging voortvloeit uit wijziging van een wettelijk voorschrift, collectieve arbeidsovereenkomst of regeling door of namens een daartoe bevoegd
  bestuursorgaan, waarnaar is verwezen op grond van lid 2". Lid 2 laat alleen een verwijzing naar een cao of zo'n regeling toe. Hoort "waarnaar is verwezen" ook bij het wettelijk voorschrift, dan geldt de uitzondering voor een wet in formele zin nooit. Richtlijn (EU) 2019/1152 heeft dat gat niet: art. 6 lid 2
  koppelt de verwijzing ook aan "wettelijke, bestuursrechtelijke of statutaire bepalingen", maar art. 4 lid 3 staat zo'n verwijzing ook toe. Wij lezen dat een wijziging van een wettelijk voorschrift nooit hoeft te worden opgegeven (`art7_655_lid3_cao`); dat gaat verder dan de richtlijn, die een verwijzing in de opgave vraagt.
- **7:658a lid 6 noemt een groep die volgens de rest van de zin grotendeels buiten het lid valt.** Het gaat om "de personen, bedoeld in artikel 29, tweede lid, onderdelen a, b en c" van de Ziektewet "die laatstelijk met hem een arbeidsovereenkomst zijn aangegaan". Onderdeel a gaat juist over wie een arbeidsverhouding heeft die volgens
  art. 4 of 5 Ziektewet als dienstbetrekking "wordt beschouwd", zoals een betaalde stagiair (art. 4 lid 1 onder g). Art. 4 lid 2 Arbeidsomstandighedenwet en art. 63a lid 1 Ziektewet zeggen "in dienstbetrekking stond" en "stonden". De plicht uit het Burgerlijk Wetboek ontbreekt dan naar de letter, maar de eigenrisicodrager moet de stagiair wel begeleiden, met een plan van aanpak, "als zou hij in een
  privaatrechtelijke dienstbetrekking tot de eigenrisicodrager staan" (art. 63a lid 1 Ziektewet met art. 26 lid 2 WIA of art. 71b lid 3 WAO). Zie `stagiair_geenTaakBW`.

### Ontslag, overgang en uitzenden (titel 10, afdeling 8, 9 en 11)

- **7:670a lid 1 neemt naar de letter de verkeerde zin weg** (`art7_670a_lid1_verkeerdOnderdeel`): het zet "artikel 670, lid 1, onderdeel a" opzij, maar dat is de uitzondering die het opzegverbod na twee jaar laat eindigen. Een zieke die niet meewerkt, zou zo langer beschermd zijn dan een die meewerkt. Bedoeld is het verbod zelf.
- **7:670 lid 8 verwijst naar "artikel 662, lid 2, onderdeel a"** (`art7_670_lid8_verkeerdLid`). De omschrijving van overgang staat in lid 1 onder a; lid 2 heeft geen onderdelen.
- **Titel 10 verwijst telkens naar "artikel 7, onderdeel a, van de Algemene Ouderdomswet"**, zoals in 7:660a lid 2. Dat artikel heeft twee leden; bedoeld is lid 1, onderdeel a.
- **7:670 lid 4 zegt twee keer hetzelfde over de secretaris** (`art7_670_lid4_dubbeleZin`): de laatste zin, over de ondernemingsraad, staat al in de zin ervoor.
- **7:668a lid 13 en 14 geven naar de letter geen ondergrens** (`art7_668a_lid13_geenOndergrens`): de tussenpoos kan "worden verkort tot ten hoogste drie maanden", dus ook tot nul. Dan breekt een vrije dag de keten.
- **Voor de vergoeding van 7:682 lid 7 geldt geen vervaltermijn** (`art7_686a_lid4_zonderLid7`): 7:686a lid 4 noemt van 7:682 alleen de leden 1 tot en met 5.
- **7:686a lid 9 stuurt elk verzoek naar de kantonrechter, 2:131 en 2:241 houden dat over een bestuurder juist bij hem weg** (`art7_686a_lid9`). Lid 9 maakt geen voorbehoud.
- **Na een lange onderbreking begint de telling van 26 weken opnieuw voor de keten, maar niet voor het loon** (`art7_691_lid4_lid7_verschil`): 7:691 lid 4 en 5 noemen de termijn van lid 7 niet, lid 8 wel.
- **Bij payrolling blijft 7:628 lid 7 gelden zonder dat het iets kan doen** (`art7_692a_lid1_628`): het verlengt de periode van lid 5, dat 7:692a lid 1 uitsluit. 7:691 lid 7 sluit alle drie uit.
- **Een payrollkracht zonder loongarantie is geen oproepkracht** (`art7_628a_lid9_payroll`): 7:628a lid 9 onder b noemt 7:628 lid 5 en 7 en 7:691 lid 7, maar niet 7:692a lid 2.
- **7:693 geldt "ongeacht het … toepasselijke recht", maar alleen voor een schip van 7:695 lid 1** (`art7_693_ongeachtRecht`). Een schip onder andere vlag valt daar alleen onder als Nederlands recht geldt.
- Redactie: 7:665a "Wet op de ondernemingraden"; 7:659 lid 2 "gijzeling" waar art. 585 Rv "lijfsdwang" zegt; 7:672 lid 12 "het lid 11"; in 7:681 lid 1 onder b ontbreekt "of" voor "een naar aard en strekking vergelijkbaar opzegverbod".

### Pakketreis (titel 7A)

- **Een dagtocht valt tussen wal en schip.** Een pakket van minder dan 24 uur zonder overnachting valt buiten titel 7A (7:501 lid 2 onder a), terwijl 6:230h lid 2 onder h "pakketreizen, als bedoeld in artikel 500 van Boek 7" ook uitzondert van de
  informatieplicht van 6:230m. Naar de letter geldt geen van beide (`art7_501_dagpakketTussenwal`).
- **7:500 onder b en onder e stellen dezelfde drie eisen met een ander voegwoord.** Onder b staat "of" tussen de eisen waaronder een toeristische dienst bijzaak is, onder e "en". Wij lezen ook bij b alle drie samen.
- **7:508 lid 3 onder c laat de organisator "de gevolgen" van niet antwoorden vertellen, maar de titel zegt niet wat die zijn** (`art7_508_lid2_antwoord`).
- **7:510 lid 11 mist een zin van de richtlijn.** Art. 13 lid 8 van Richtlijn (EU) 2015/2302 eindigt met: "De organisator mag zich niet beroepen op onvermijdbare en buitengewone omstandigheden om aansprakelijkheid uit hoofde van lid 7 van dit
  artikel te beperken indien de betrokken vervoerder zich daarop krachtens het toepasselijke recht van de Unie niet kan beroepen." Niet gezocht is of die zin elders is omgezet.
- **7:511 lid 8 noemt een ingetrokken verordening.** Verordening (EG) nr. 1371/2007 verviel op 7 juni 2023; de verwijzing geldt als een naar Verordening (EU) 2021/782 (art. 40 daarvan). Ook het platform van Verordening (EU) nr. 524/2013 in 7:504
  lid 3 onder g bestaat niet meer.

### Betalingstransactie (titel 7B)

- **7:520 lid 1 onder a verwijst twee keer naar het verkeerde lid.** De kosten bij een weigering staan in 7:533 lid 3 en niet in lid 1, die bij een herroeping in 7:534 lid 6 en niet in lid 5 (`art7_520_lid1_verkeerdeLeden`).
- **7:520 lid 4 noemt "Verordening (EU) nr. 2015/571".** De verordening over afwikkelingsvergoedingen is nr. 2015/751.
- **7:528 lid 5 verwijst voor de bewijslast van de betaalinitiatiedienst naar 7:527 lid 2**; zij staat in lid 1, tweede zin (`art7_528_lid5_verkeerdLid`).
- **7:515 lid 1 noemt geen valuta, en lid 2 zondert voor vreemde valuta 7:535 tot en met 7:540 uit.** Leest men lid 1 letterlijk, dan gelden die artikelen toch en werkt lid 2 nooit. Wij laten lid 2 voor lid 1 gaan.
- **7:522a lid 3 noemt nog "Richtlijn 95/46/EG"**; die is vervangen door de AVG (art. 94 AVG).
- **Wie via een betaalinitiatiedienst betaalt, staat er bij een bank buiten Europa anders voor.** 7:515 lid 3 zondert "543 tot en met 545" uit en 7:545a niet; en 7:545 (kosten en rente) noemt alleen 7:543 en 7:544.
- Redactie: 7:536 lid 1 heeft alleen na a een "en", terwijl elk van de drie gevallen genoeg is; 7:541 lid 1, tweede zin, mist "of" in "geen valutawissel is, er een valutawissel is".

### Verzekering (titel 17)

- **Een levensverzekering verjaart na vijf jaar, maar na een claimbrief en afwijzing al na drie.** 7:985 noemt alleen de eerste termijn; 7:942 lid 2 geeft na stuiting "een nieuwe verjaringstermijn van drie jaren" (`art7_985_en_942`).
- **Bij te weinig dekking gaat de gewonde volgens 6:107 voor zijn naasten, en volgens 7:954 niet.** 6:107 lid 4 laat aanspraken van derden niet "ten nadele van het recht op schadevergoeding van de gekwetste" gaan; 7:954 lid 5 verdeelt de uitkering "naar
  evenredigheid" over "elk der benadeelden" (`art7_954_lid5_en_6_107`).
- **7:938 lid 1 noemt opzet alleen in de eerste zin.** Naar de letter is na opzettelijke verzwijging geen premie verschuldigd over een later vol jaar zonder risico, en wel als er nooit risico was. Wij laten de uitzondering voor beide zinnen gelden.
- **Bij een aansprakelijkheidsverzekering stuit een claimbrief naar de letter niet.** 7:942 lid 3 laat de verjaring "in afwijking van lid 2, eerste zin" stuiten door onderhandeling (`art7_942_lid3_onderhandeling`).
- **Of een uitvaartpolis te belenen is, blijft open.** 7:976 zet 7:978 lid 1 opzij maar noemt 7:979 niet, dat gaat over "de verzekering als bedoeld in artikel 978 lid 1".
- **Wie onverplicht meebetaalt, heeft bij het onderling verhaal geen maatstaf.** 7:961 lid 2 stelt hem gelijk "voor de toepassing van lid 1", maar lid 3 rekent met bedragen waarvoor een verzekeraar "kan worden aangesproken".

### Franchise (titel 16)

- **7:921 lid 1 noemt bij het niveau de kosten van onderdeel c niet, lid 2 wel.** In de slotzin van lid 1 gaat het om "deze investering, vergoeding, opslag of andere financiële bijdrage of verwachte omzetderving". Of voor andersoortige kosten altijd
  instemming nodig is, blijft daardoor open. Wij laten het niveau ook daarvoor gelden (`art7_921_drempel`).

### Agentuur (titel 7, afdeling 4)

- Redactie: 7:428 lid 2 "waarop de de Wet op het financieel toezicht".

### Huwelijk: voltrekking en erkenning (titel 3, afdeling 1)

- **15 januari 1999 valt onder geen van de leden 2 en 3 van art. 10:34.** Lid 2 geldt voor huwelijken "voor 15 januari 1999", lid 3 voor huwelijken "na 15 januari 1999" (`art10_34_gat15Januari1999`). Bij 1 januari 1990 is
  er net zo'n gat: lid 1 sluit huwelijken "voor" die dag uit en lid 2 begint "na" die dag (`art10_34_lid2_dagZelfNiet`).
- **Bij welke band hoort de Nederlandse nationaliteit in art. 10:32 onder a?** Er staat "reeds gehuwd was of een geregistreerd partnerschap had gesloten met een persoon die de Nederlandse nationaliteit bezat of zelf de
  Nederlandse nationaliteit bezat of in Nederland zijn gewone verblijfplaats had". De zin laat open of dat ook voor het eerdere huwelijk geldt. Dat maakt uit voor een tweede huwelijk zonder band met Nederland. Wij lezen het
  alleen bij het partnerschap (`art10_32_onderA_grenzen`).
- **Art. 11 van het Verdrag noemt het geregistreerd partnerschap niet als grond om erkenning te weigeren**, en art. 10:32 onder a wel. Of dat met het Verdrag strookt, is niet beslist; art. 14 laat weigering ook toe bij
  kennelijke strijd met de openbare orde.

### Maatschap, bruikleen en rente (Boek 7A)

- **7A:1662 lid 2 verwijst naar de artikelen 1584-1623, die vervallen zijn** (`art7A_1662_huurVervallen`). De huur staat sinds 2003 in titel 4 van Boek 7.
- **7A:1657 noemt een algehele maatschap, en 7A:1658 kent alleen die van winst en verbiedt die van goederen** (`art7A_1658_alleenWinst`).
- **7A:1670 lid 2 geeft geen maat als alle vennoten alleen hun nijverheid inbrengen** (`art7A_1670_nijverheid`): er is dan geen vennoot die het minst heeft ingebracht. Redactie: "degenen die slechts zijne nijverheid heeft ingebragt".
- **7A:1676 onder 1° zegt dat een vennoot ook het aandeel van de anderen bindt, 7A:1679 dat dit zonder volmacht niet kan.** Het eerste gaat kennelijk over de vennoten onderling; dat staat er niet.
- **Vennoten die samen een opdracht aannemen, zijn voor een tekortkoming ieder voor het geheel aansprakelijk (7:407 lid 2), voor de schulden van de maatschap naar gelijke delen** (`art7A_1680_en_7_407`).
- **7A:1783 noemt bij een geschatte zaak alleen het verlies, niet de beschadiging** (`art7A_bruikleen_toeval`).

### Boek 10: de overige titels

- **Art. 10:59 noemt alleen de ontbinding.** De afdeling en art. 10:57 gaan over "ontbinding van het huwelijk of scheiding van tafel en bed", maar de weigering wegens de openbare orde geldt naar de tekst alleen voor een
  "ontbinding van het huwelijk". De regel weigert daarom een scheiding van tafel en bed niet op die grond (`art10_59_tafelEnBed`).
- **Art. 10:95 lid 3 wijst niets aan als geen recht toestemming eist.** Bij meer nationaliteiten geldt het recht "volgens hetwelk toestemming is vereist". Eist geen ervan haar, dan is er geen recht; wij nemen het eerste. Art. 10:105
  lid 2 heeft hetzelfde.
- Redactie: art. 10:100 lid 4 "artikel 98lid 1", en art. 10:104 "inderlandelijke adoptie".
