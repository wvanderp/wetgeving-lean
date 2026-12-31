# Burgerlijk Wetboek

BWBR0005288, toestand van 2026-12-09, [brontekst](https://wetten.overheid.nl/BWBR0005288/2026-12-09). Elk boek heeft een eigen nummer en versie; 9 december 2026 is de nieuwste daarvan.

## Uitgewerkt

- Bronnen (BWB-repository, geldend op 25 december 2026): Boek 1 BWBR0002656 (toestand 5-7-2025; voor "ontzetting" ook 1-11-2014), Boek 2 BWBR0003045 (1-7-2026), Boek 3 BWBR0005291 (1-7-2025), Boek 4 BWBR0002761 (1-7-2025), Boek 5 BWBR0005288 (1-1-2024), Boek 6 BWBR0005289 (9-12-2026), Boek 7 BWBR0005290 (9-12-2026), Boek 7A BWBR0006000 (1-7-2025), Boek 10 BWBR0030068 (1-7-2026).
- Zaak, onroerend en roerend (3:2, 3:2a, 3:3) in `Boek3/Zaken.lean`: `art3_2_zaak`, `art3_3_onroerend`, `art3_3_lid2_roerend`.
- `Boek1/CurateleEnGezag.lean`: `staatOnderCuratele` voor 3:7 lid 1 a, `ontzet_letterlijk` en `ontzet_ruim` voor 3:7 lid 1 b. `art3_3_onroerend` en `rechtsgrondVanZeggenschap` voor 3:6 lid 2 j en 3:22 lid 1.
- `Boek1/Naamgebruik.lean` (1:9) en `Boek1/BeedigdeVerklaring.lean` (1:45) voor de [Wet BRP](../WetBasisregistratiePersonen/README.md); `Boek1/Minderjarigheid.lean` (1:233) voor de [Wet tijdelijk huisverbod](../WetTijdelijkHuisverbod/README.md).
- `art3_296_lid1_veroordeling` in `Boek3/Rechtsvorderingen.lean` (veroordeling tot nakoming) en `Boek6/OnrechtmatigeDaad.lean` (6:162) voor de [zaak over consulaire bijstand in Gaza](../../../Rechtspraak/RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md).
- `Boek6/Incassokosten.lean` (6:96 lid 2 onder c en lid 4–7): wanneer een consument incassokosten moet betalen. De hoogte staat in het [Besluit vergoeding voor buitengerechtelijke incassokosten](../BesluitVergoedingIncassokosten/README.md). Toestand 9-12-2026.
- `Boek6/AlgemeneVoorwaarden.lean` (6:231 onder a, 6:236 aanhef en 6:238 lid 2): bij twijfel geldt de uitleg die voor de consument het gunstigst is. Gebruikt in het [scenario over decemberzegels](../Postwet2009/Scenarios/DecemberzegelsVanVorigJaar.lean). Toestand 9-12-2026.
- Spel en weddenschap (7A:1825, 7A:1826 lid 1, 7A:1828) in `Boek7A/SpelEnWeddenschap.lean`, voor de [Wet op de kansspelen](../WetOpDeKansspelen/README.md). Gelezen in de toestand van 1-7-2025; die van 1-1-2019 luidt hetzelfde.

## Gewijzigd sinds de toestand van 1 januari 2024

De tekst van alle artikelen is met een script vergeleken. Van de artikelen met een regel zijn gewijzigd:

- **1:5 lid 1 en 3** (1 juli 2025): wie alleen adopteert, geeft het kind zijn naam, tenzij hij voor de oude naam of een combinatie kiest.
- **1:16 lid 3**: de ambtenaar van de burgerlijke stand mag ook in dienst zijn van een openbaar lichaam of bedrijfsvoeringsorganisatie.
- **1:282a lid 2** (nieuw): de gezamenlijke voogdij eindigt daags na verzending als de beschikking uitvoerbaar bij voorraad is.
- **3:83 lid 3 en 4, 3:94 lid 5, 3:239 lid 5** (1 juli 2025): een verbod op overdracht of verpanding van een handelsvordering is nietig, en de mededeling gebeurt schriftelijk. Voor oude afspraken geldt dat vanaf 1 oktober 2025 ([Overgangswet](../OvergangswetNieuwBurgerlijkWetboek/README.md) 85a).
- **3:288 onder f** (1 juli 2025): een voorrecht voor kinderalimentatie.
- **3:305a lid 2 onder a**: de uitzondering voor een bestuur met niet-uitvoerende bestuurders is geschrapt, omdat 2:44a en 2:291a niet in werking zijn.
- **3:305ca** (nieuw, 8 november 2024): vorderingen voor zakelijke gebruikers van platforms ([Verordening (EU) 2019/1150](../../Europa/VerordeningOnlineTussenhandel/README.md) 14).
- **3:310 lid 2** (1 mei 2024): bij gaswinning uit het Groningenveld begint de termijn van dertig jaar na de laatste bodembeweging.

Alleen de woorden zijn anders in 1:198, 1:227 (het College in plaats van de stichting), 1:230, 1:253g, 1:253o, 1:298, 1:322, 1:342 en 3:305. In Boek 2, 6, 7, 7A en 10 raakt geen wijziging een regel; 6:193c, 7:271 en 7:277 staan alleen in een toelichting, en die klopt nog.

## Boek 1: personen- en familierecht

Elk geldend artikel van Boek 1 heeft een regel. Toestand 5 juli 2025 van BWBR0002656. Alle bestanden staan in `Boek1/`.

| Titel | Artikelen | Bestand |
|---|---|---|
| 1 Algemene bepalingen | 1:1–1:3 | `Verwantschap.lean` |
| 2 Naam | 1:4–1:9 | `Naam.lean`, `Naamgebruik.lean` |
| 3 Woonplaats | 1:10–1:15 | `Woonplaats.lean` |
| 4 Burgerlijke stand | 1:16–1:29f | `BurgerlijkeStand.lean`, `GeboorteEnOverlijden.lean`, `LatereVermeldingen.lean` |
| 5 Huwelijk | 1:30–1:80 | `HuwelijkVereisten.lean`, `BeedigdeVerklaring.lean`, `HuwelijkVoltrekking.lean`, `Nietigverklaring.lean` |
| 5A Geregistreerd partnerschap | 1:80a–1:80g | `GeregistreerdPartnerschap.lean` |
| 6 Rechten en plichten van echtgenoten | 1:81–1:92a | `RechtenEchtgenoten.lean` |
| 7 Gemeenschap van goederen | 1:93–1:113 | `Gemeenschap.lean` |
| 8 Huwelijkse voorwaarden | 1:114–1:143 | `HuwelijkseVoorwaarden.lean` |
| 9 en 10 Ontbinding, scheiding van tafel en bed | 1:149–1:183 | `Echtscheiding.lean` |
| 11 Afstamming | 1:197–1:212 | `Afstamming.lean` |
| 12 Adoptie | 1:227–1:232 | `Adoptie.lean` |
| 13 Minderjarigheid | 1:233–1:244 | `Minderjarigheid.lean`, `Minderjarigen.lean` |
| 14 Gezag | 1:245–1:377 | `OuderlijkGezag.lean`, `Kinderbescherming.lean`, `Voogdij.lean`, `VoogdijBewind.lean` |
| 15 Omgang en informatie | 1:377a–1:377g | `Omgang.lean` |
| 16 Curatele | 1:378–1:391 | `CurateleEnGezag.lean`, `Beschermingsmaatregelen.lean`, `Curatele.lean` |
| 17 Levensonderhoud | 1:392–1:408 | `Levensonderhoud.lean` |
| 18 Afwezigheid en vermissing | 1:409–1:430 | `Vermissing.lean` |
| 19 Bewind | 1:431–1:449 | `Beschermingsmaatregelen.lean`, `Beschermingsbewind.lean` |
| 20 Mentorschap | 1:450–1:462 | `Beschermingsmaatregelen.lean`, `Mentorschap.lean` |

### Voor andere regelingen

- `Verwantschap` (lijn en graad, ook `totEnMet n`) en `Stamboom.verwantschap`, dat de graad opzoekt in een lijst van ouderbanden. De [Grondwet](../Grondwet/README.md) gebruikt dezelfde graad (`graad_alsBW`).
- `art1_233_minderjarig` en `Datum.leeftijdBereikt` voor leeftijd.
- `Gezagstoets` voor de vier maten waarmee de rechter over gezag beslist, `Voogdhandeling.kantonrechterNodig` voor machtigingen en `Beschermingsmaatregel` voor curatele, bewind en mentorschap.
- Gekoppeld: 1:255 en 1:241 lid 3 ([Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md) 77aa en 442a), 1:349 ([Awb](../AlgemeneWetBestuursrecht/README.md) 8:21) en 1:409 ([Wet op de economische delicten](../WetEconomischeDelicten/README.md) 11).

### Zonder regel

- 1:262a: ingetrokken voordat het in werking trad; de tekst verwijst nog naar de Wet op de jeugdzorg.
- 1:424: vervallen. Het BWB voert het nog zonder de status "vervallen", zodat `dekking` het als ontbrekend telt.
- 1:18 lid 4: nog niet in werking.

### Gekozen lezingen

- **1:5 lid 7**: een kind van zestien kiest niet zelf bij adoptie door één persoon, omdat de tekst een betrekking "met beide ouders" eist. Andere lezing: wel, omdat het lid naar heel lid 3 verwijst.
- **1:5 lid 11**: alleen de hele naam telt. De tekst zegt niet wat er bij een combinatie van namen gebeurt (`art1_5_lid11_lezingen`).
- **1:19e**: de melding van een te late geboorteaangifte volgt de verlenging van de Algemene termijnenwet.
- **1:25 lid 1 onder b**: "c en d" is gelezen als "of".
- **1:31**: geldt voor alle paren, niet alleen voor "een man en een vrouw" (`art1_31_letterlijk`).
- **1:41**: aanverwantschap is geen huwelijksbeletsel.
- **1:64**: precies zes getuigen.
- **1:157 lid 1**: de duur van het huwelijk loopt tot de inschrijving van de echtscheiding. Andere lezing: tot de indiening van het verzoek.
- **1:201 lid 2**: bij een kind dat minderjarig overleed, loopt de termijn vanaf de dag dat het achttien zou zijn geworden. Andere lezing: zijn bijzondere curator had al kunnen verzoeken.
- **1:230 lid 2, laatste zin**: het verzoek moet uiterlijk zes maanden na de geboorte binnen zijn.
- **1:297 lid 3**: letterlijk gelezen.
- **1:331a en 1:332a**: de grond van 1:255 is wel vereist, al noemen de artikelen die niet.
- **1:377e lid 3**: ontzegging voor onbepaalde tijd telt als "twee jaar of meer".
- **1:383 lid 7, 1:435 lid 7 en 1:452 lid 7**: bij "drie of meer personen" telt de nieuwe benoeming mee. Andere lezing: alleen wie al benoemd is.
- **1:397**: onderhoudsplichtigen dragen bij naar draagkracht; hoe zwaar hun verhouding tot de gerechtigde weegt, blijft een oordeel van de rechter. Binnen een rang van 1:400 zegt de wet niet hoe de rechter verdeelt.
- "Binnen een jaar na" een dag loopt tot en met dezelfde datum een jaar later.

Open normen ("in het belang van het kind", "klemmende redenen", "gewichtige redenen") en feiten zijn invoer.

## Boek 3: vermogensrecht in het algemeen

Elk geldend artikel van Boek 3 met een norm heeft een regel. Toestand 1 juli 2025 van BWBR0005291. De bestanden staan in `Boek3/`, tenzij anders vermeld.

| Titel | Artikelen | Bestand |
|---|---|---|
| 1 Algemene bepalingen | 3:1–3:15 | `Zaken.lean` (3:2–3:3), `Goederen.lean`; 3:8 in `Boek5/Rechten.lean` |
| 1 Elektronisch verkeer, administratie | 3:15a–3:15j | `ElektronischVerkeer.lean`, `Boek2/Administratie.lean` |
| 1 Openbare registers | 3:16–3:31 | `OpenbareRegisters.lean` |
| 2 Rechtshandelingen | 3:32–3:59 | `Rechtshandelingen.lean`, `Handelingsbekwaamheid.lean`, `Pauliana.lean`, `Vernietiging.lean` |
| 3 Volmacht | 3:60–3:79 | `Volmacht.lean` |
| 4 Verkrijging en verlies | 3:80–3:98 | `Verkrijging.lean`, `Derdenbescherming.lean` (3:86–3:88) |
| 4 Verjaring van bezit | 3:99–3:106 | `VerkrijgendeVerjaring.lean` |
| 5 Bezit en houderschap | 3:107–3:125 | `Bezit.lean` |
| 7 Gemeenschap | 3:166–3:200 | `Gemeenschap.lean`, `Verdeling.lean` (3:195–3:200) |
| 8 Vruchtgebruik | 3:201–3:226 | `Vruchtgebruik.lean` |
| 9 Pand en hypotheek | 3:227–3:275 | `Zekerheid.lean` (3:227–3:235), `Pand.lean`, `Hypotheek.lean` (vanaf 3:260) |
| 10 Verhaal en retentierecht | 3:276–3:295 | `Verhaal.lean`, `Kinderalimentatie.lean` (3:288 onder f) |
| 11 Rechtsvorderingen | 3:296–3:305e | `Rechtsvorderingen.lean`, `CollectieveActie.lean` (3:305a–3:305e) |
| 11 Verjaring | 3:306–3:326 | `Verjaring.lean`, `VerjaringStrafbaarFeit.lean` (3:310 lid 4) |

`Samenhang/HandelaarCultuurgoed.lean` vergelijkt de handelaar van 3:87a lid 2 met die van art. 437 van het [Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md).

De schakelbepalingen 3:15, 3:15c, 3:59, 3:79 en 3:326 staan samen in `Schakelbepaling` (`Goederen.lean`). `Evenredig.lean` bevat geen artikel, maar het rekenwerk voor delen naar evenredigheid.

### Om te hergebruiken

- `Goed` met `Goed.registergoed` en `Goed.roerendOfToonder`; `Wetenschap.teGoederTrouw` (3:11).
- `Overdracht.geldig` (titel, bevoegdheid, levering) en `Overdracht.verkrijgt` (met derdenbescherming); `Goed.levering` geeft per goed de vereiste levering.
- `Vordering.laatsteDag` en `verjaringMet` voor verjaring met stuiting en verlenging; `Vernietigingspoging.slaagt` voor een beroep op vernietiging.
- `Vertegenwoordiging.gebonden` (volmacht), `Bezitsrekening` (3:120 en 3:121), `Deelgenootschap` en `Toedeling`.
- `Inschrijving.gaatVoor` en `Hypotheekrecht.gaatVoor` voor de rang, `verdeelOpbrengst` en `Executie.verdeling` voor de opbrengst.
- Gekoppeld: de [Awb](../AlgemeneWetBestuursrecht/README.md) (3:310, 3:316 en 3:324 voor 8:93, 4:105 en 4:110) en Boek 1 (1:89, 1:99, 1:135, 1:253l, 1:375, 1:383, 1:441 en 1:442).

### Zonder regel

- 3:126 (titel 6, Bewind): "Gereserveerd". `dekking` telt het als ontbrekend.
- 3:15b, 3:92a, 3:204 en 3:15e lid 2: vervallen. 3:232 bestaat niet.

### Gekozen lezingen

- **3:37 lid 3**: komt een verklaring door toedoen van de ontvanger niet of te laat aan, dan werkt zij vanaf de dag waarop zij anders was aangekomen.
- **3:46**: "tot in de derde graad" is tot en met de derde graad.
- **3:52 lid 1 onder a**: hoorde de wettelijke vertegenwoordiger niets, dan loopt de termijn vanaf het einde van de onbekwaamheid. De stoornis van 3:34 valt onder d.
- **3:83 lid 3**: alleen een afspraak wijkt; de wet of de aard van het recht kan een handelsvordering nog onoverdraagbaar maken.
- **3:86 lid 3**: de drie jaar lopen tot en met dezelfde datum als de diefstal.
- **3:94 lid 5 en 3:239 lid 5**: een mondelinge mededeling heeft bij een handelsvordering geen gevolg (3:39). Andere lezing: het is een ordevoorschrift.
- **3:99**: voor een beperkt recht of aandeel telt het goed waar het op rust.
- **3:178 lid 3 en 5**: van een te lange uitsluiting van verdeling blijft het toegestane deel over. Andere lezing: zij is helemaal nietig.
- **3:180**: een afspraak om niet te verdelen bindt een schuldeiser niet, omdat het artikel alleen 3:178 lid 3 noemt.
- **3:188 lid 3**: drie jaar vanaf de laatste van de twee momenten.
- **3:249**: drie volle dagen tussen aankondiging en verkoop.
- **3:260**: ook de keuze van woonplaats is een voorwaarde voor een geldige hypotheek. Andere lezing: alleen een ordevoorschrift.
- **3:264 lid 7**: de vergoeding van de huurder komt na alle hypotheken; dat klopt als elke hypotheekhouder het huurbeding kan inroepen.
- **3:292**: het retentierecht heeft dezelfde rang als kosten tot behoud (3:284). De wet regelt die samenloop niet.
- **3:305a lid 2 onder a**: of niet-uitvoerende bestuurders als toezichthoudend orgaan tellen, is invoer. De toelichting (Kamerstukken II 36 638, nr. 3) zegt dat de bestaande praktijk kan doorgaan.
- **3:305a lid 6**: representativiteit en de eis over de financier blijven ook in het lichte regime gelden.
- **3:310 lid 2**: "de laatste daardoor veroorzaakte bodembeweging" is de laatste van de hele gaswinning, ook als die dit huis niet raakte.
- **3:319 lid 2**: de "oorspronkelijke" termijn is de korte. Dat maakt alleen bij 3:310a verschil.
- **8:93 Awb met 3:310**: ook de twintig jaar beginnen pas als het besluit is vernietigd.
- "Binnen" of "na verloop van" een aantal jaren loopt tot en met dezelfde datum. Bedragen zijn hele centen, naar beneden afgerond.

Het overgangsrecht (Overgangswet nieuw Burgerlijk Wetboek), ook dat bij 3:310 lid 5, is niet uitgewerkt, behalve art. 85a bij 3:83 lid 3. Voorrechten uit andere wetten, zoals dat van de fiscus, staan niet in de rangorde.

### Verwijzingen naar boeken die nog niet zijn uitgewerkt

Deze staan in de docstring bij het artikel en zijn te koppelen zodra het andere boek er is.

| Boek | Bepaling | Nodig voor |
|---|---|---|
| 2 | 2:24b (staat in Lean, nog niet gekoppeld) | 1:383, 1:435, 1:452 |
| 2 | 2:1, 2:44a, 2:291a (staan in Lean, nog niet gekoppeld) | 3:305a, 3:305b |
| 2 | 2:309, 2:334a | 3:80 |
| 4 | 4:29, 4:30, 4:34–4:38, 4:63–4:92, 4:126 (staan in Lean, nog niet gekoppeld) | 1:133 |
| 4 | titel 5 afdeling 7 (staat in Lean, nog niet gekoppeld) | 3:168, 3:221 |
| 6 | 6:2, 6:60, titel 2 afdeling 3 | 3:166, 3:92, 3:179 |
| 6 | 6:198, 6:212 | 3:120, 3:121, 3:243 |
| 6 | 6:228–6:230 | 3:199 |
| 7 | de rest van titel 7 (opdracht en behandelingsovereenkomst) | 1:90; 1:453 |
| 7 | 7:936 | 3:287 |

## Boek 2: rechtspersonen

De algemene regels over rechtspersoonlijkheid, publicatie, doeloverschrijding, bestuur en aansprakelijkheid staan in
[AlgemeneBepalingen.lean](Boek2/AlgemeneBepalingen.lean) (2:1–2:9 en 2:11). De regels voor administratie en boekjaar
staan in [Administratie.lean](Boek2/Administratie.lean) (2:10 en 2:10a). Voor 2:12–2:16 legt
[Besluitvorming.lean](Boek2/Besluitvorming.lean) vast wie mag stemmen, hoe een nieuwe stemming tot stand komt en wanneer
een besluit kan worden bekrachtigd, bevestigd of vernietigd. Bij art. 2:15 lid 5 begint de termijn na de vroegste van
voldoende openbaarmaking, kennisname en kennisgeving.

[ConsolidatieEnMicro.lean](Boek2/ConsolidatieEnMicro.lean) bevat de grenzen van het microregime, het meetellen van groepscijfers
en uitzonderingen op consolidatie (2:395a, 2:396 lid 2, 2:397 lid 2, 2:407 en 2:408).
De beperkte balans en winst- en verliesrekening zijn opgenomen. Gelijkwaardigheid van de stukken en de fiscale grondslagen
zijn invoer. De indieningstermijnen, taalvereisten en vrijstellingen staan in [Openbaarmaking.lean](Boek2/Openbaarmaking.lean) (2:394).

[OntbindingEnVereffening.lean](Boek2/OntbindingEnVereffening.lean) werkt 2:17–2:19, 2:21–2:23c en 2:25 uit.
[OntbindingKamer.lean](Boek2/OntbindingKamer.lean) bevat 2:19a–2:19c.
[ArchiefOntbondenRechtspersoon.lean](Boek2/ArchiefOntbondenRechtspersoon.lean) bevat de bewaartermijn,
bewaarderskeuze en inzage na beëindiging uit 2:24. Voor 2:19c lid 2 staan de overeenkomstig toepasselijke
artikelen van de Faillissementswet als afhankelijkheden vermeld. Details van faillissementsafwikkeling ontbreken.
De gevolgen van de voorlopige voorzieningen uit 2:22 zijn gemodelleerd met de inschrijving en de kennis van de wederpartij.

[Vereniging.lean](Boek2/Vereniging.lean), [Verenigingsvergadering.lean](Boek2/Verenigingsvergadering.lean) en
[Verenigingsbestuur.lean](Boek2/Verenigingsbestuur.lean) modelleren de geldende artikelen van titel 2 over akte,
lidmaatschap, vergaderingen, bestuur, toezicht en jaarstukken.
Bij art. 2:49 lid 6 volgt de ontheffing van rechtswege uit [de samenhang met de Awb](Samenhang/Verenigingsontheffing.lean).

### Coöperatie, onderlinge en wat de rechtsvormen delen

| Bestand | Artikelen | Onderwerp |
|---|---|---|
| [`Kapitaalvennootschap.lean`](Boek2/Kapitaalvennootschap.lean) | gedeeld | stemmingen (`Stemming`), beursnotering (`Notering`), vrij vermogen (`Vermogensstand`), termijnen |
| [`Bestuursverbod.lean`](Boek2/Bestuursverbod.lean) | 2:20a, 2:22a | wie na een verbod niet mag besturen; aandelen bevriezen |
| [`Bestuurstaken.lean`](Boek2/Bestuurstaken.lean) | 2:34a, 2:44a, 2:129a | uitvoerende en niet uitvoerende bestuurders |
| [`Cooperatie.lean`](Boek2/Cooperatie.lean) | 2:53a–2:63 | naam, tekort, jaarrekening, uittreden, onderlinge |
| [`Structuurregime.lean`](Boek2/Structuurregime.lean) | 2:63a–2:63c, 2:63e, 2:63h–2:63j; 2:152–2:154, 2:157, 2:160, 2:161, 2:164 | wanneer het structuurregime geldt en wat het vraagt |
| [`CooperatieToezicht.lean`](Boek2/CooperatieToezicht.lean) | 2:63d, 2:63f–2:63h, 2:63j, 2:63k | benoeming van commissarissen bij de grote coöperatie |

Art. 2:44a en 2:63k zijn nog niet in werking (Stb. 2020, 507); de regels zeggen dat zelf (`art2_44a_inwerking`). Het grensbedrag van 2:63b en 2:153 is invoer: het
koninklijk besluit staat niet in Lean en is niet gezocht.

Gekozen lezingen:

- **2:20a lid 1**: "ten minste drie jaar" is een minimum; de rechter kan langer opleggen. Het verbod loopt tot en met dezelfde datum drie jaar later.
- **2:55 lid 3**: het aandeel van wie niet betaalt, gaat ineens naar evenredigheid over de anderen. Dat geeft hetzelfde als eerst omslaan en dan bijbetalen.
- **2:55 lid 1**: bij langere statutaire termijnen tellen hele jaren.
- **2:62 onder c**: "79-89" en "90-92" lopen tot en met art. 89 en 92 zelf, dus zonder 89a, 92a en 92b.
- **2:63b lid 2 onder b**: "krachtens wettelijke verplichting" is de plicht van art. 2 van de Wet op de ondernemingsraden, niet een cao-plicht of een vrijwillige raad.
- **2:63g lid 2**: de benoeming werkt pas als twee maanden zonder bezwaar voorbij zijn. Andere lezing: zij werkt meteen en vervalt bij bezwaar.
- **2:63j lid 1 onder f**: "gelijk aan een vierde" is ten minste een vierde, zoals in 2:164.

### Naamloze vennootschap (titel 4)

| Bestand | Artikelen | Onderwerp |
|---|---|---|
| [`NvOprichting.lean`](Boek2/NvOprichting.lean) | 2:65–2:78a | akte, minimumkapitaal, guldens, inschrijven, omzetten, ontbinden |
| [`Aandelen.lean`](Boek2/Aandelen.lean) | 2:79–2:86c, 2:90, 2:91a, 2:92, 2:92b | storten, toonderstukken, register, levering |
| [`Aandelenoverdracht.lean`](Boek2/Aandelenoverdracht.lean) | 2:87–2:89a, 2:92a | blokkeringsregeling, stemrecht bij vruchtgebruik en pand, uitkoop |
| [`NvInbreng.lean`](Boek2/NvInbreng.lean) | 2:93–2:94c | handelen voor de oprichting, bankverklaring, inbreng in natura, kopen van een oprichter |
| [`EigenAandelen.lean`](Boek2/EigenAandelen.lean) | 2:95–2:98d | uitgifte, voorkeursrecht, inkoop, steun aan kopers, dochters |
| [`NvVermogen.lean`](Boek2/NvVermogen.lean) | 2:99–2:105 | kapitaalvermindering, verzet, jaarrekening, winst |
| [`NvVergadering.lean`](Boek2/NvVergadering.lean) | 2:107–2:116 | goedkeuring van grote besluiten, ondernemingsraad, bijeenroepen, agenda, bedenktijd |
| [`NvStemmen.lean`](Boek2/NvStemmen.lean) | 2:117–2:128 | deelnemen, registratiedag, aantal stemmen, certificaten, besluiten, statuten wijzigen |
| [`NvBestuur.lean`](Boek2/NvBestuur.lean) | 2:129–2:134, 2:136–2:139, 2:142a, 2:150 | besturen, vertegenwoordigen, benoemen, ontslaan, aansprakelijkheid bij faillissement |
| [`NvBezoldiging.lean`](Boek2/NvBezoldiging.lean) | 2:135–2:135b, 2:145 | beloningsbeleid, bonus, verslag |
| [`NvToezicht.lean`](Boek2/NvToezicht.lean) | 2:140–2:149, 2:166–2:170 | commissarissen, vrouwen en mannen, verbonden partijen |
| [`NvStructuur.lean`](Boek2/NvStructuur.lean) | 2:153–2:164a | vrijstelling en verzwakt regime, voordracht, vertrouwen opzeggen |

[`Samenhang/OndernemingsraadInVennootschap.lean`](Samenhang/OndernemingsraadInVennootschap.lean) verbindt het standpunt van de ondernemingsraad (2:107a, 2:134a) met de Wet op de ondernemingsraden.
[`Scenarios/DirecteurMoetWeg.lean`](Scenarios/DirecteurMoetWeg.lean) volgt een belegger die de directeur van een beursfonds wil ontslaan.

Bedragen zijn hele eurocenten. De omrekenkoers van de gulden is invoer; de stellingen gebruiken 2,20371.

Gekozen lezingen:

- **2:67a lid 1**: afronden gaat naar de dichtstbijzijnde cent.
- **2:67c lid 2**: "na 1 januari 2002" is vanaf 2 januari 2002.
- **2:69 lid 2**: de drie voorwaarden moeten alle zijn vervuld voordat de aansprakelijkheid stopt ("en").
- **2:72 lid 1 en 2**: "binnen vijf maanden voor de omzetting" loopt tot en met dezelfde datum vijf maanden later.
- **2:74 lid 2**: ook als alleen het gestorte deel te klein is, moet de rechtbank ontbinden.
- **2:82 lid 9**: de vennootschap kreeg de aandelen op 1 januari 2021, dus melden kon tot en met 1 januari 2026.
- **2:86a lid 1**: het aandeel gaat al over door de notariële akte; alleen de uitoefening van de rechten wacht op erkenning, betekening of inschrijving.
- **2:87 lid 2**: een beslissing na afloop van de termijn telt niet; de goedkeuring geldt dan al als verleend.
- **2:92a lid 3**: bij verstek onderzoekt de rechter zelf alleen lid 1; de bezwaren van lid 4 moet een verweerder aanvoeren.
- **2:93 lid 3**: "binnen een jaar na de oprichting" loopt tot en met dezelfde datum een jaar later.
- **2:94a lid 7**: de reserve blijft tot twee jaar na het tijdvak van lid 6 onder d, dus drie jaar na het deponeren. Betalingen gaan er ook in die tijd af.
- **2:98 lid 2 en 3**: bij een verkrijging om niet geldt de vermogenstoets niet, maar de eis van een tijdige jaarrekening en de grens van de helft wel.
- **2:98a lid 3**: na drie jaar gaat over wat er dan te veel is, naar het bezit op dat moment.
- **2:98a lid 5**: "van overeenkomstige toepassing op elk eigen aandeel … dat zij gedurende een jaar houdt": na een jaar gaan al deze aandelen over, ook onder een tiende.
- **2:98b**: "het tweede lid van het vorige artikel" is 2:98a lid 2, zodat ook aandelen op naam op de bestuurders overgaan.
- **2:100 lid 6**: de uitzondering vraagt een nieuw kapitaal van ten minste het eigen vermogen.
- **2:105 lid 4**: "ten vroegste de eerste dag van de derde maand voor de maand": bij bekendmaking in september is dat 1 juni.
- **2:105 lid 7**: een statutaire termijn van vijf jaar of korter verandert niets aan de verjaring van 3:308.
- **2:114b lid 5**: de bedenktijd wordt geteld vanaf de dag na de laatste dag voor een agendaverzoek, ook als dat verzoek eerder kwam.
- **2:114a en 2:115**: terugtellen gaat in gewone dagen; de Algemene termijnenwet is niet toegepast.
- **2:116**: op een verkeerde plaats is alleen nodig dat het hele kapitaal er is; algemene stemmen vraagt het artikel niet.
- **2:118 lid 4**: een plafond is toelaatbaar als een groter bezit per gewone stem nooit meer krijgt dan een kleiner.
- **2:120 lid 1**: zonder uitgebrachte stemmen is er geen staking, maar geen besluit.
- **2:120 lid 5**: onthoudingen zijn geen uitgebrachte stemmen.
- **2:130 lid 3**: een grens die de wet niet toelaat, zoals een maximumbedrag, werkt naar buiten nooit, ook niet tegen wie haar kende.
- **2:132a en 2:142a**: groot is een nv na twee balansdata boven de grenzen en tot zij er twee achter elkaar onder zit. Zijn van een groep meer functies een voorzitterschap, dan telt de groep hooguit één keer dubbel.
- **2:134 lid 2**: de statuten mogen geen hogere drempel stellen dan 2:133 lid 2; de kapitaaleis is als "de helft" ingevuld.
- **2:135a lid 2**: een hogere statutaire meerderheid dan drie vierde werkt niet; bij een lagere blijft de volstrekte meerderheid nodig.
- **2:138 lid 6**: "drie jaren voorafgaande aan het faillissement" loopt tot en met dezelfde datum.
- **2:142b lid 2**: of de raad evenwichtig is, wordt gemeten naar de zittende leden; "evenwichtiger" is een lid van het geslacht dat het minst voorkomt.
- **2:153 lid 3 onder b**: een groep met precies evenveel werknemers binnen als buiten Nederland is niet vrijgesteld; bij 2:155 lid 2 geldt de uitzondering dan juist wel.
- **2:158 lid 7**: vier weken overleg moeten vol zijn voordat het verzoek wordt ingediend.
- **2:161 lid 2 en 3**: gelezen zoals bij de coöperatie (2:63i), met dezelfde gronden.
- **2:169 lid 1**: "niet in het kader van de normale bedrijfsvoering of niet onder normale marktvoorwaarden": één van beide is genoeg om de regels te laten gelden.

### Besloten vennootschap (titel 5)

Elk geldend artikel heeft een regel per lid. Luidt een lid hetzelfde als bij de nv, dan staat het nummer als attribuut bij de definitie van titel 4; het bestand van de bv zegt welke dat zijn en bewijst de verschillen.

| Bestand | Artikelen | Onderwerp |
|---|---|---|
| [`BvOprichting.lean`](Boek2/BvOprichting.lean) | 2:175a–2:186, 2:189, 2:189a | elektronische akte, geen minimumkapitaal, omzetten, ontbinden |
| [`BvAandelen.lean`](Boek2/BvAandelen.lean) | 2:190–2:194, 2:196–2:196c, 2:199, 2:201, 2:202 | storten, verplichtingen in de statuten, register, levering |
| [`BvOverdracht.lean`](Boek2/BvOverdracht.lean) | 2:195, 2:197, 2:198, 2:201a | aanbieden, vruchtgebruik, pand, uitkoop |
| [`BvVermogen.lean`](Boek2/BvVermogen.lean) | 2:203–2:216 | flexibele inbreng, eigen aandelen, kapitaalvermindering, uitkeringstoets |
| [`BvVergadering.lean`](Boek2/BvVergadering.lean) | 2:187, 2:217–2:238 | beursgenoteerde bv, vergaderrecht, stemrechtloze aandelen, besluiten, statuten |
| [`BvBestuur.lean`](Boek2/BvBestuur.lean) | 2:239–2:260 | aanwijzingen, benoemen per soort aandelen, aansprakelijkheid, commissarissen |
| [`BvStructuur.lean`](Boek2/BvStructuur.lean) | 2:262–2:276 | structuurregime, streefcijfer |

Gekozen lezingen:

- **2:175a lid 3**: de termijn telt vanaf de dag na de laatste van de twee data; werkdagen zijn die van de Algemene termijnenwet.
- **2:175a lid 5**: "tijdens of in de drie jaren voorafgaand aan" het faillissement loopt tot en met dezelfde datum drie jaar later.
- **2:175a lid 6**: alleen wie het buitenlandse verbod heeft gemeld, is uitgesloten, zoals er staat. Andere lezing: ook wie het verzweeg.
- **2:187**: van de genoemde artikelen van titel 4 staan die een regel van titel 5 vervangen apart van die er alleen bij komen. Het artikel zelf maakt dat onderscheid niet.
- **2:192 lid 3 en 2:195 lid 4**: wie niet instemde met een afwijkende prijsregel, krijgt de prijs volgens deskundigen.
- **2:192 lid 4**: na het verzoek vervalt de opschorting alleen als de aandeelhouder niet hoeft aan te bieden.
- **2:195 lid 7**: "onderscheidenlijk": elk geval heeft zijn eigen verzoeker.
- **2:198 lid 3**: de statuten kunnen van beide eerste zinnen afwijken; bij 2:197 lid 3 alleen van de tweede.
- **2:206a lid 1**: "voor zover de statuten niet anders bepalen" geldt ook voor het voorkeursrecht zelf.
- **2:207a lid 1**: een verkrijging waarna de bv haar schulden niet kan betalen, is niet nietig: het artikel noemt alleen de reserves en de statuten. Andere lezing: wel, omdat 2:207 lid 2 haar verbiedt.
- **2:207d lid 1**: "slechts anders dan om niet … indien het bestuur … heeft ingestemd" is gelezen als: tegen betaling alleen met instemming, om niet altijd.
- **2:216 lid 2**: het bestuur moet weigeren als het de betalingsproblemen voorziet, en mag om geen andere reden weigeren.
- **2:224 lid 1**: plaats en tijd noemt het lid niet; de regel eist ze dus niet.
- **2:225 en 2:224a**: terugtellen gaat in gewone dagen, zoals bij de nv.
- **2:244 lid 1**: een ander orgaan kan volgens de statuten ontslaan, maar niet schorsen.
- **2:253**: wat een soortvergadering benoemt, telt niet mee voor het derde deel dat "anderen" mogen benoemen.
- **2:268 lid 4 en 5**: het standpunt van de ondernemingsraad hoeft niet te worden afgewacht; de zin daarover in 2:158 ontbreekt.

### Stichting (titel 6)

[`Stichting.lean`](Boek2/Stichting.lean) bevat 2:285 lid 2 en 3 en 2:286–2:304, met de nog niet geldende 2:291a (Stb. 2020, 507; `art2_291a_inwerking`). Dat zwijgen op een verzoek om ontheffing een stichting wel en een bv niet helpt, staat in
[`Stichtingsontheffing.lean`](Samenhang/Stichtingsontheffing.lean).

Gekozen lezingen:

- **2:285 lid 3**: "ideële of sociale strekking" is een oordeel en dus invoer; aan oprichters en organen helpt het niet.
- **2:286 lid 2**: ook in een testament kunnen de statuten alleen Fries zijn bij een zetel in Fryslân ("ook dan").
- **2:287**: de zetel van de notaris geldt alleen als de statuten er geen noemen; dat 2:286 lid 4 er een eist, maakt het artikel niet zinloos.
- **2:290**: alleen uitkeringen van niet meer dan een kwart horen in het eigen register, zoals er staat.
- **2:292 lid 2**: een losse bestuurder zonder statutaire bevoegdheid bindt de stichting nooit; schijn van bevoegdheid (3:61) blijft buiten de regel.
- **2:295**: "te allen tijde": de termijn van een jaar van 2:15 lid 5 geldt niet.
- **2:297a lid 1**: de cijfers voor de grens worden als invoer gegeven, met de totale baten in plaats van de omzet.
- **2:298 lid 3**: het verbod loopt tot en met dezelfde datum vijf jaar later.

Verwijzingen binnen het BW naar artikelen die nog geen regel hebben, te koppelen zodra titel 8 en 9 en Boek 7 er zijn:

| Bepaling | Nodig voor |
|---|---|
| 2:71 lid 3 (verwijst naar 2:351 en 2:352, die nu zijn uitgewerkt) | – |
| 2:239a | 2:346 lid 2 |
| 2:383c–2:383e | 2:135, 2:135b |
| 2:398 lid 5 | 2:297a |
| 2:403, 2:415, 2:427 | 2:53a, 2:58, 2:101, 2:210, 2:245, 2:300 |
| 7:631 | 2:304 |
| 7:904 | 2:343c |
| 7:671b, 7:671c | 2:131, 2:241 |

De Wet giraal effectenverkeer (2:82) staat niet in Lean, evenmin als de richtlijnen 2006/43/EG en 2013/34/EU (2:94a), de verordeningen
(EG) 2157/2001 en 1435/2003 over de Europese vennootschap en coöperatie (2:153), (EU) 596/2014 over marktmisbruik en (EU) 1024/2013 over bankentoezicht (2:167 en 2:169) en de internationale
verslaggevingsstandaarden (2:167).

### Geschillenregeling (titel 8, afdeling 1)

[`Geschillenregeling.lean`](Boek2/Geschillenregeling.lean) werkt 2:336–2:343c uit; 2:342a is vervallen en heeft geen regel. Elk geldend lid met een norm heeft een regel. De artikelen van het Wetboek van Burgerlijke Rechtsvordering (71 lid 4, 186–191, 190 lid 4, 202 lid 1, 223, 271, 279, 282 lid 1) staan als `vereist`. Binnen het BW zelf, 2:351, 2:352 en 7:904 lid 1 en 2, hebben nog geen regel; ze staan in de tabel hierboven en in een opmerking in het bestand, niet als `vereist` (dat mag niet naar de eigen regeling).

Gekozen lezingen:

- **2:338 lid 1**: het verbod eindigt op de dag van onherroepelijkheid. De andere lezing: tot en met die dag.
- **2:339 lid 3**: "alsmede" geeft twee alternatieve gronden. De andere lezing: beide moeten gelden.
- **2:340 lid 1**: tegen een prijsbeschikking staat hoger beroep open. De tekst zwijgt daarover; 2:341a lid 1 gaat ervan uit.
- **2:341 lid 1**: een betekening telt op de dag zelf mee, terwijl de tekst "nadat" zegt; de kop van het bestand legt dat vast.

Open:

- **2:337 lid 1 en 2:340 lid 3**: "voorzover" laat een gedeeltelijke afwijking of een gedeeltelijk onredelijke prijs toe. Het model kent geen onderdelen van een afwijking, dus dat blijft open (staat in de kop).
- **2:343 lid 1, bv-tak**: de toets van 2:207 en de uitkeringstoets zijn niet gemodelleerd; de gedeeltelijkheid van de prijs ook niet.
- **2:343 lid 3 en 2:341 lid 5–6**: de bedragen van de billijke verhoging en de kostenverdeling zijn niet berekend, alleen of ze mogen.

Nagekeken: 31 december 2026, door een tegenlezer die de regels niet schreef, met de officiële tekst naast elk lid van 2:336–2:343c. Elf bevindingen: negen hersteld, één stelling herschreven (2:337, arbitrage; geen fout in de tekst), en 2:343c lid 1 bleek geen fout. De drie open punten staan hierboven. Breekproef: 113 veranderingen, 111 gevangen; de twee overige zijn gelijkwaardig.

### Recht van enquête (titel 8, afdeling 2)

[`Enquete.lean`](Boek2/Enquete.lean) werkt 2:344–2:359 uit; 2:359b staat in het openbaar bod, zie hieronder. Geen artikel is vervallen. Elk geldend lid met een norm heeft een regel, behalve de discretionaire bevoegdheden van 2:349a lid 1 (ambtshalve horen) en 2:357 lid 1 en 2.

Gekoppeld:

- de tijdelijke aanstelling door de ondernemingskamer (2:349a lid 2, 2:356 onder c) aan de toezichtflags van 2:132a, 2:138, 2:142a, 2:142b en 2:248;
- de deskundigen (2:350 lid 3, 2:351, 2:352) aan 2:92a lid 5 en 2:201a lid 5;
- het verweerschrift en de verschijning (2:349a lid 1, 2:355 lid 3 en 5) aan 2:114b lid 4 en 2:336a lid 4 en 5, met de lezing dat de tekst "behandeling" zegt en niet "mondelinge behandeling";
- de termijn van 2:355 lid 2 aan het Atw-model, met de verlenging bij weekend en feestdag;
- 2:344 onderdeel b aan de WOR (`Onderneming.wettelijkVerplicht`, art. 2 lid 1 WOR), met de stelling `art2_344_wor`.

Gekozen lezingen:

- **2:346 lid 1 onder b**: "tot een nominale waarde van € 225 000" leest als ondergrens. De tekst zegt "tot", wat op een plafond wijst; dat staat in de kop met de redenering.
- **2:346 lid 1 onder d**: op de beurs telt de honderdste of de slotkoers van € 20 miljoen, ook onder € 22,5 miljoen.
- **2:349a lid 2**: een onmiddellijke voorziening is niet de ontbinding; de motivering loopt via 2:358 lid 1.
- **2:350 lid 4**: de zienswijze van de rechtspersoon is vereist alleen als hij in de procedure is verschenen.
- **2:355 lid 2**: de termijn van twee maanden. De premisse dat de dag van nederlegging niet meetelt, is een lezing zonder bron in de Atw-tekst; de maandklem op de laatste dag van de maand is een modelkeuze.

Open:

- de omvang van het onderzoek (2:345, 2:346);
- de hoogte van het maximum voor de kosten van het onderzoek (2:350 lid 3);
- de inlichtingsplicht voor de nauw verbonden rechtspersoon (2:351 lid 2), met de lezing dat die niet van de machtiging afhangt;
- de tweede zin van 2:352a (vragen bij getuigen);
- de publicatie in de Staatscourant (2:353 lid 4);
- het verweer van de ECB (2:348; verordening 1024/2013, niet in Lean).

Nagekeken: door twee subagents die de regels niet schreven, op 31 december 2026. De eerste ronde vond zes fouten en de tweede acht punten. De schrijver heeft de laatste ronde hersteld; een nieuwe tegenlezer heeft die herstellingen niet meer nagelopen. Breekproef: 105 veranderingen, 104 gevangen; de overige is gelijkwaardig.

### Het openbaar bod (titel 8, afdeling 3)

[`OpenbaarBod.lean`](Boek2/OpenbaarBod.lean) werkt 2:359a–2:359d uit. Elk geldend lid heeft een regel, behalve de punten die de kop als open noemt: "op korte termijn" (2:359b lid 2), de hoogte van de vergoeding (2:359b lid 3), de bijzondere rechten in de vergadering en de inhoud daarvan (2:359b lid 2), en de bevoegdheden van de deskundigen (2:350 lid 3, 2:351, 2:352, via 2:359c lid 6). De richtlijn 2004/25/EG (2:359b lid 4) staat niet in Lean.

Gekoppeld:

- de statutaire bepaling van 2:359b lid 1 onder a aan de bedenktijd van 2:114b (stelling `enquete_359b_lid1_a_bedenktijd`; zwakker dan de statuten-variant, zoals de docstring zegt);
- de rente, het aantal deskundigen en de rechterlijke volgorde van 2:359c en 2:359d aan 2:92a;
- de groepsmaatschappij aan 2:24b;
- de termijn van 2:359b lid 4 (achttien maanden terug, geklemd op de laatste dag van de maand) en de drie maanden van 2:359c lid 3 aan het Atw-model, voor zover de Atw-tekst dat regelt; het niet-meetellen van de dag en de maandklem zijn modelkeuzes en staan in de kop.

Gekozen lezingen:

- 2:114b lid 1: de uitzondering voor "die geen gebruik maakt van 359b lid 1 onderdeel a" geldt voor de vennootschap, dus voor alle noteringen;
- de tijdige oproep van 42 dagen is voorwaarde voor de goedkeuring van de algemene vergadering;
- 2:359c lid 6: de rechter kan altijd deskundigen bevelen.

Open (staat in de kop): de samenhang van 2:359b–2:359d met een invoer van 2:359a is niet bewezen; "van wie hij het adres kent" (2:359c lid 8) is niet gemodelleerd; het bod op aandelen van de vennootschap zelf (2:359b lid 1, aanhef) is niet als voorwaarde ingevoerd; de uitkeringen in het meervoud (2:359c lid 6) houdt `art2_92a_prijs` als één uitkering bij.

Nagekeken: door een subagent die de regels niet schreef, op 31 december 2026; de vergelijkingen met de tekst leverden tien bevindingen op, waarvan de duidelijke fouten zijn hersteld. De breekproef is niet opnieuw gedraaid na de herstelling; de vier getalgrenzen van de eerste ronde zijn afzonderlijk gevangen.

### Nagekeken: breekproef op titel 1 tot en met 4

Op 30 december 2026 zijn in de nieuwe bestanden alle veranderingen van één getal, teken, voorwaarde of waarheidswaarde geprobeerd die het script kende, elk in een kopie buiten de repo. Alleen het bestand zelf is
daarbij opnieuw gecontroleerd. Teksten en keuzes tussen gevallen zijn niet veranderd.

| Deel | Geprobeerd | Eerst onopgemerkt | Daarna gevangen met een stelling | Maakt geen verschil |
|---|---|---|---|---|
| Titel 1 tot en met 3 en de gedeelde definities | 374 | 49 | 33 | 16 |
| Titel 4 | 1310 | 100 | 62 | 38 |

De laatste kolom gaat vooral over vaste waarden voor een deel van een gedeelde regel dat niet wordt gebruikt, en over artikelen die nog niet in werking zijn. De bestaande bestanden van titel 1 en 2 zaten niet in de
proef. Bij het nalezen is één fout gevonden en hersteld, in 2:105 lid 8.

## Boek 4: erfrecht

Alle 234 geldende artikelen hebben een regel; art. 4:99 is vervallen. Bron: BWBR0002761, toestand 1 juli 2025.

| Bestand | Artikelen | Onderwerp |
|---|---|---|
| [`Algemeen.lean`](Boek4/Algemeen.lean) | 4:1–4:8 | onwaardigheid, schulden van de nalatenschap en hun rang (`Boedel`), echtgenoot en stiefkind |
| [`Erfopvolging.lean`](Boek4/Erfopvolging.lean) | 4:10, 4:115, 4:117, 4:130 | wie de wet roept; erfstelling, legaat en last |
| [`Versterf.lean`](Boek4/Versterf.lean) | 4:9, 4:11, 4:12 | erfdelen, halfbroers, het kwart van een ouder, plaatsvervulling |
| [`WettelijkeVerdeling.lean`](Boek4/WettelijkeVerdeling.lean) | 4:13–4:18 | alles naar de langstlevende, een vordering voor elk kind |
| [`Wilsrechten.lean`](Boek4/Wilsrechten.lean) | 4:19–4:27 | goederen in plaats van geld als er een stiefouder is |
| [`AndereWettelijkeRechten.lean`](Boek4/AndereWettelijkeRechten.lean) | 4:28–4:33, 4:35–4:41 | blijven wonen, verzorging, som ineens, bedrijfsovername |
| [`UitersteWil.lean`](Boek4/UitersteWil.lean) | 4:42–4:54 | wat een uiterste wilsbeschikking is, wilsgebreken, uitleg, verval |
| [`Begunstigden.lean`](Boek4/Begunstigden.lean) | 4:55–4:62 | wie kan testeren en wie niets mag krijgen |
| [`LegitiemePortie.lean`](Boek4/LegitiemePortie.lean) | 4:63–4:78 | hoe groot de legitieme is, giften, aftrek |
| [`LegitiemeVordering.lean`](Boek4/LegitiemeVordering.lean) | 4:34, 4:79–4:92 | opeisen, inkorten, vervallen |
| [`VormUitersteWil.lean`](Boek4/VormUitersteWil.lean) | 4:93–4:114 | notaris, codicil, noodtestament, herroepen |
| [`Legaten.lean`](Boek4/Legaten.lean) | 4:118–4:129 | vermindering, opeisbaarheid, giften die als legaat gelden |
| [`LastenEnVoorwaarden.lean`](Boek4/LastenEnVoorwaarden.lean) | 4:131–4:141 | lasten, stichting bij testament, tijdsbepaling en voorwaarde |
| [`Executeurs.lean`](Boek4/Executeurs.lean) | 4:142–4:152 | benoeming, taak, loon en einde |
| [`TestamentairBewind.lean`](Boek4/TestamentairBewind.lean) | 4:153–4:181 | belang, bevoegdheid, uitwinning en einde |
| [`Erfgenamen.lean`](Boek4/Erfgenamen.lean) | 4:116, 4:182–4:189 | opvolging, aansprakelijkheid, boedelregister, verklaring van erfrecht |
| [`Aanvaarding.lean`](Boek4/Aanvaarding.lean) | 4:190–4:201 | zuiver, beneficiair of verwerpen |
| [`Vereffening.lean`](Boek4/Vereffening.lean) | 4:202–4:226 | vereffenaar, uitdeling, verhaal achteraf |
| [`VerdelingNalatenschap.lean`](Boek4/VerdelingNalatenschap.lean) | 4:15 lid 3, 4:227–4:233 | toerekening en inbreng |

[`Samenhang/OpheffingEnBeslag.lean`](Samenhang/OpheffingEnBeslag.lean) verbindt art. 1:110 met de bewarende maatregelen van art. 768 Wetboek van Burgerlijke Rechtsvordering.
[`Samenhang/ErfrechtEnGemeenschap.lean`](Samenhang/ErfrechtEnGemeenschap.lean) verbindt Boek 4 met art. 1:12, 1:94, 1:104 en 3:219, en
[`Samenhang/BewindInHandelsregister.lean`](Samenhang/BewindInHandelsregister.lean) met de Handelsregisterwet 2007.
[`Scenarios/OnterfdeDochter.lean`](Scenarios/OnterfdeDochter.lean) volgt een onterfd kind naast een weduwe.

Bedragen zijn hele getallen en worden bij delen naar beneden afgerond. Redelijkheid, billijkheid, gewichtige redenen, behoefte en de bedoeling van
de erflater zijn invoer. Rechtspraak over Boek 4 is niet geraadpleegd.

### Gekozen lezingen in Boek 4

- **Termijnen**: op een termijn van hoogstens drie maanden past de Algemene termijnenwet (art. 4 van die wet), op een langere niet. "Niet opeisbaar voordat zes maanden zijn verstreken" is opeisbaar vanaf de dag erna.
- **4:7 lid 2**: legaten en giften die als legaat gelden staan niet in de rangorde en komen achteraan (4:120 lid 1). Voorrechten en zekerheden uit Boek 3 zijn niet meegenomen.
- **4:12**: binnen een staak zijn halfbroers niet onderscheiden, omdat 4:11 lid 2 naar de band met de erflater kijkt.
- **4:31 lid 1**: "niet met vruchtgebruik belaste goederen": "niet" hoort bij "belaste". Andere lezing: `art4_31_niet`.
- **4:45 lid 2**: een vervreemdingsverbod vervalt zonder de beschikking mee te nemen, ook als het de beslissende beweegreden was; de nietigheid staat alleen in lid 1.
- **4:82**: het uitstel tot het overlijden gaat ook bij insolventie van de langstlevende door. Andere lezing: 4:81 lid 2 geldt daarnaast.
- **4:95 lid 1**: een onderhandse wil van wie niet kon lezen is nietig ("kan niet geldig worden gemaakt"). Andere lezing: vernietigbaar (4:109 lid 4).
- **4:167**: een bewind dat alleen in een gemeenschappelijk belang is ingesteld, valt onder lid 2; lid 3 geldt pas als het ook voor de rechthebbende zelf is.
- **4:192 lid 4**: aanvaardt een mede-erfgenaam beneficiair voordat de gestelde termijn afloopt, dan geldt wie blijft zwijgen als beneficiair en niet als zuiver aanvaardend.
- **4:233 lid 2**: wie meer kreeg dan zijn aandeel, valt uit de verdeling weg; de anderen delen de boedel met alleen hun eigen inbreng.

### Wat bij Boek 4 nog ontbreekt

De Faillissementswet, de Auteurswet, de Wet op de naburige rechten, het Besluit boedelregister, de twee besluiten over noodtestamenten (4:100 en 4:102) en de Erfrechtverordening (EU) 650/2012 staan nog niet in Lean, evenmin als art. 673–679 en
87 Rv. De Faillissementswet weegt het zwaarst: de vereffening leent er de verrekening, de positie van pand- en hypotheekhouders, de verzekeringen en de uitdelingslijst van.
Het overgangsrecht is niet uitgewerkt.

## Boek 5: zakelijke rechten

Toestand 1 januari 2024 van BWBR0005288. De bestanden staan in `Boek5/`.

| Titel | Artikelen | Bestand |
|---|---|---|
| 1 Eigendom in het algemeen | 5:1–5:3, 5:17 | `Eigendom.lean`; de soorten rechten in `Rechten.lean` |
| 2 Eigendom van roerende zaken | 5:4, 5:14–5:16, 5:18, 5:19 | `RoerendeZaken.lean` |
| 2 Vinder en schat | 5:5–5:13 | `Vinderschap.lean` |
| 3 Eigendom van onroerende zaken | 5:20–5:28 | `Rechten.lean` (5:20 lid 1), `OnroerendeZaken.lean` (ook 5:48) |
| 3 Grens langs water en duin | 5:29–5:36 | `Oeverlijn.lean` |
| 4 Naburige erven | 5:37–5:47, 5:49, 5:52, 5:53, 5:59 | `Burenrecht.lean` |
| 4 Vensters, overbouw en noodweg | 5:50, 5:51, 5:54–5:58 | `BouwenEnToegang.lean` |
| 5 Mandeligheid | 5:60–5:69 | `Mandeligheid.lean` |
| 6 Erfdienstbaarheden | 5:70–5:84 | `Erfdienstbaarheden.lean` (ook 5:92) |
| 7 Erfpacht | 5:85–5:100 | `Erfpacht.lean` |
| 8 Opstal | 5:101–5:105 | `Opstal.lean` |
| 9 Appartementsrechten, algemeen | 5:106–5:123 | `Appartementsrechten.lean` |
| 9 Vereniging van eigenaars, verzekering | 5:124–5:138 | `VerenigingVanEigenaars.lean` |
| 9 Wijziging en opheffing | 5:139–5:147 | `WijzigingEnOpheffing.lean` |

Elk geldend artikel van Boek 5 heeft een regel. Art. 5:137 komt in de geldende tekst niet voor.

`Samenhang/Erftoegang.lean` vergelijkt het betreden van een erf (5:22) met verboden toegang (art. 461 [Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md)).

Om te hergebruiken: `art5_2_kanOpeisen` met een `Houdtitel` (ook retentierecht), `Eigenaarsgebruik.vrij`, `Toestemming.voldoende` (toestemming of een machtiging van de kantonrechter), `Splitsingsakte.voldoet` en `Appartementsverdeling.bijdragen`.

### Nog niet gekoppeld in Boek 5

- **5:12**: het Besluit gevonden voorwerpen (BWBR0005172) staat niet in Lean. Welke zaken niet kostbaar zijn en wie is vrijgesteld van aangifte, is daarom invoer van `Vondst`.
- **5:21 lid 3, 5:33, 5:40, 5:109, 5:121, 5:126, 5:127a en 5:147**: `vereist` naar de Wet luchtvaart, Omgevingswet, Kadasterwet, Wet op het financieel toezicht en het Wetboek van Burgerlijke Rechtsvordering; die artikelen staan nog niet in Lean.

Nagekeken op 30 december 2026 met een breekproef: in 65 getrokken regels één getal, teken of voorwaarde veranderd. Tien veranderingen bleven eerst onopgemerkt; twee daarvan maakten geen verschil, voor de andere acht zijn stellingen toegevoegd.

### Gekozen lezingen in Boek 5

- **5:6 lid 1**: zijn aangifte en mededeling beide gedaan, dan loopt het jaar vanaf de eerste.
- **5:9**: de verplichting tegenover een vinder die eigenaar werd, vervalt met de maand van 5:11.
- **5:14 lid 3**: wijzen waarde en verkeersopvatting een andere hoofdzaak aan, dan beslist de verkeersopvatting.
- **5:28 lid 2**: "aan wie het onderhoud is overgenomen" is gelezen als "van wie".
- **5:29**: een overstroming geldt tot tien jaar als tijdelijk. Andere lezing: de rechter kan eerder vaststellen dat zij blijvend is.
- **5:36 en 5:59**: "niet bevaarbaar" is bij elke watergang één kenmerk, zonder onderscheid tussen stromend water, sloot en gracht.
- **5:71 lid 1**: een plicht tot aanbrengen bestaat alleen naast een last om te dulden of niet te doen ("bovendien"); een onderhoudsplicht (lid 2) kan de enige last zijn.
- **5:75 lid 6**: bij mandeligheid mogen beiden het aangebrachte gebruiken en haalt niemand het alleen weg.
- **5:87 lid 2**: "in verzuim … over twee achtereenvolgende jaren" vraagt voor elk van de twee jaren verzuim in de zin van 6:81.
- **5:89 lid 2**: de akte kan geen andere bestemming toestaan zonder toestemming; lid 1 en 3 noemen de akte, lid 2 niet. Toestemming in de akte zelf is toestemming van de eigenaar.
- **5:94**: gelezen als 3:217, waarmee de tekst vrijwel gelijk is.
- **5:101 lid 2**: een "ander zakelijk recht" is elk beperkt recht behalve opstal zelf, en het appartementsrecht.
- **5:119 lid 2**: alleen een hogere premie komt voor rekening van wie verbouwde.
- **5:122 lid 5**: zonder verklaring van het bestuur is de koper niet beperkt aansprakelijk. Andere lezing: hij is dan nergens voor aansprakelijk.
- **5:133 lid 2**: bij een tegenstrijdig belang geldt een andere voorziening uit lid 1 niet.
- **5:136 lid 4 onder b**: na het besluit om niet te herstellen moeten drie volle maanden voorbij zijn.
- **5:139 lid 2**: een voltallige en eenstemmige vergadering mag via 2:42 lid 3 ook de vijftien dagen overslaan.
- **5:141**: een wijziging zonder vereiste medewerking of toestemming is vernietigbaar; zonder akte of inschrijving is er geen wijziging.
- **5:143 lid 2**: noemt 5:139 lid 2 niet, zodat een meerderheid de splitsing niet kan opheffen.
- Een termijn waarna iets mag (5:6, 5:8) loopt tot dezelfde datum later. Een termijn waarbinnen iets moet (5:10, 5:11, 5:31) volgt de Algemene termijnenwet.

## Boek 6: verbintenissenrecht

Toestand 9 december 2026 van BWBR0005289. De bestanden staan in `Boek6/`. Wat hier niet staat, staat in de tabel onder [Boeken 2, 4, 6, 7 en 10](#boeken-2-4-6-7-en-10-overige-regels-en-definities).

| Titel | Artikelen | Bestand |
|---|---|---|
| 1 Schadevergoeding | 6:95–6:110 | `Schadevergoeding.lean`, `Incassokosten.lean` (6:96), `SchadeVanNaasten.lean` (6:107 en 6:108), `VerhaalWerkgever.lean` (6:107a) |
| 1 Geldschulden | 6:111–6:126 | `Geldschulden.lean`, `WettelijkeRente.lean` (6:119, 6:119a, 6:120, 6:125) |
| 1 Verrekening | 6:127–6:141 | `Verrekening.lean` (6:127 en 6:129), `VerrekeningGevolgen.lean` |
| 2 Overgang van vorderingen, subrogatie | 6:142–6:154 | `OvergangVorderingen.lean` |
| 2 Schuld- en contractsoverneming, afstand, vermenging | 6:155–6:161 | `OvergangSchulden.lean` |
| 3 Onrechtmatige daad | 6:162–6:168 | `OnrechtmatigeDaad.lean` (6:162), `OnrechtmatigeDaadGevolgen.lean` |
| 3 Aansprakelijkheid voor personen | 6:169–6:172 | `AansprakelijkheidVoorPersonen.lean` (ook 6:168 lid 2) |
| 3 Aansprakelijkheid voor zaken, opstallen en dieren | 6:173, 6:174, 6:179–6:184 | `AansprakelijkheidVoorZaken.lean` |
| 3 Gevaarlijke stoffen, stortplaatsen en mijnbouw | 6:175–6:178 | `GevaarlijkeStoffen.lean` (ook 6:181 lid 3) |
| 3 Productaansprakelijkheid | 6:184a–6:193 | `Productaansprakelijkheid.lean` |
| 3 Oneerlijke handelspraktijken | 6:193a–6:193j | `OneerlijkeHandelspraktijken.lean`, `Overeenkomst.lean` (6:193a) |
| 3 Mededingingsrecht | 6:193k–6:193t | `Mededinging.lean` (6:193k), `MededingingSchade.lean` |
| 3 Misleidende en vergelijkende reclame | 6:194–6:196 | `MisleidendeReclame.lean` |
| 3 Verhaalsrechten | 6:197 | `Verhaalsrechten.lean` |
| 4 Zaakwaarneming | 6:198–6:202 | `Zaakwaarneming.lean` |
| 4 Onverschuldigde betaling en verrijking | 6:203–6:212 | `OnverschuldigdeBetaling.lean`, `Verrijking.lean` |
| 5 Informatie van dienstverrichters, toegankelijke webwinkels | 6:230a–6:230fd | `Dienstverrichters.lean` |
| 5 Handelaar en consument | 6:230g–6:230n, 6:230u, 6:230v | `Consumenteninformatie.lean`, `Overeenkomst.lean` (6:230g) |
| 5 Bedenktijd | 6:230o–6:230t, 6:230v lid 8 | `Bedenktijd.lean` |
| 5 Financiële diensten op afstand | 6:230w–6:230z | `FinancieleDienstOpAfstand.lean` |
| 5 Algemene voorwaarden | 6:231–6:247 | `AlgemeneVoorwaarden.lean` (6:231 onder a, 6:238 lid 2), `ToetsingVoorwaarden.lean` |
| 5 Rechtsgevolgen van overeenkomsten | 6:248–6:260 | `GevolgenOvereenkomst.lean` |

### Om te hergebruiken in Boek 6, 7 en 8

- `Schadepost.komtInAanmerking` en `Schadebegroting.vergoeding`: welke schade telt en wat er na voordeel, eigen schuld, een maximum en matiging overblijft. `EigenSchuld` en `art6_102_onderling` verdelen tussen personen.
- `Geldschuldplaats.plaats`, `Geldbetaling.betaaldOp` en `Koersbron.omgerekend` voor waar, wanneer en in welk geld is betaald; `Handelsvertraging.rente` voor bedrijven en overheden.
- `Verrekeningsverklaring.rest` en `RekeningCourant` voor verrekening.
- `Nevenrecht.gaatMee`, `Verweermiddel.tegenwerpbaar` en `Subrogatiegrond.overgegaan` bij een andere schuldeiser; `Schuldoverneming.werktVanaf` en `Contractsoverneming.overgegaanOp` bij een andere schuldenaar.
- `OnrechtmatigeDaad.vergoedingsplicht`, `Dader.toerekenbaar`, `Werkverband.aansprakelijk` en `Risicobron.vestigt` met `Risicobron.wie` voor wie waarvoor betaalt; `gebruikerOp` zoekt wie op een dag gebruiker of exploitant was. `Productgeval.aansprakelijk` voor producten.
- `Oneerlijkheidsgrond.oneerlijk` met `Handelspraktijk.overeenkomst` voor misleiding en agressie; `Kartelvordering.laatsteDag`; `Aansprakelijkheidsregel.alleenVoorSlachtoffer` voor wat bij verhaal en subrogatie (Boek 7) niet telt; `Belangenbehartiging.zaakwaarneming`.
- `Consumentencontract.regelGeldt` (welke consumentenregels gelden), `Informatieverstrekking.voldoet`, `Bedenktijd.laatsteDag` en `Consumentencontract.ontbonden` voor Boek 7; `Voorwaardengeval.vernietigbaar` met `ZwartBeding` en `GrijsBeding`; `Contractregel.geldt`, `KwalitatieveVerplichting.bindt`, `Derdenbeding.vanaf` en `Omstandighedenverzoek.toewijsbaar`.

### Zonder regel in Boek 6

- 6:113, 6:196b en 6:196c: vervallen.

### Gekozen lezingen in Boek 6

- **6:98 en 6:109**: of schade is toe te rekenen en of een gevolg kennelijk onaanvaardbaar is, is een oordeel en dus invoer.
- **6:100, 6:101, 6:109 en 6:110**: eerst het voordeel eraf, dan de verdeling naar schuld, dan een wettelijk maximum en als laatste de matiging. De wet geeft geen volgorde, en zij maakt uit (`Schadebegroting.volgorde`).
- **6:106 onder c**: "tot in de tweede graad" is tot en met de tweede graad, zoals bij 3:46.
- **6:119a lid 4**: spreekt de schuldenaar zich niet uit en is de keuringstermijn te lang, dan telt de toegestane termijn. Andere lezing: het beding is nietig en er is geen keuringstermijn.
- **6:119b lid 5**: "langer" en "gerechtvaardigd" moeten beide; ook dan is zestig dagen het maximum.
- **6:130 lid 1**: bij een stille cessie telt de dag waarop de vordering overging, niet die van de mededeling (`art6_130_stilleCessie`). Andere lezing: 3:94 lid 3 beschermt de schuldenaar tot de mededeling, dus telt die dag.
- **6:131 lid 1**: een verjaarde vordering is te verrekenen als de bevoegdheid er al voor de verjaring was.
- **6:146 lid 2**: onbekwaamheid werkt tegen de verkrijger als hij haar kende, het papier haar toonde of zij in het register stond.
- **6:153**: rente over een tijdvak loopt dag voor dag; de dag van de overgang telt nog voor de oude schuldeiser.
- **6:155**: een toestemming van vóór de kennisgeving is een toestemming bij voorbaat (6:156) en vraagt dan een schriftelijke kennisgeving.
- **6:157 lid 4**: "bedongen rechten" is gelezen als "bedongen renten".
- **6:165 lid 1**: bij een nalaten kan een geestelijke of lichamelijke tekortkoming de schuld wegnemen; een oorzaak die voor rekening van de dader komt, blijft dan over.
- **6:173, 6:174 en 6:179**: of de bezitter ook bij kennis van het gevaar niet aansprakelijk was geweest, is een oordeel en dus invoer.
- **6:177 lid 2 onder b**: "daarmee niet bekend was of behoorde te zijn" slaat op het ontbreken van de vergunning bij de opdrachtgever.
- **6:177 lid 7**: een passage die volgens de Woo gesloten blijft, komt ook hier niet beschikbaar.
- **6:177a lid 3**: in een aangewezen gebied hoeft niet meer te worden getoetst of de schade naar haar aard door bodembeweging kan zijn ontstaan; de medewerking van lid 2 blijft nodig.
- **6:184a–6:193**: alleen het nieuwe recht is uitgewerkt. Voor producten van vóór 9 december 2026 geldt het oude ([Overgangswet](../OvergangswetNieuwBurgerlijkWetboek/README.md) 189aa); dat ontbreekt.
- **6:187 lid 3**: de Algemene termijnenwet verlengt de maand van de distributeur.
- **6:191 en 6:191a**: de termijnen beginnen op de dag zelf ("de aanvang van de dag waarop"), dus een dag eerder dan bij 3:310.
- **6:193c lid 2**: de eis dat de consument anders had besloten, geldt alleen voor onder b, omdat de zin in de tekst bij dat onderdeel hoort.
- **6:193g**: elk onderdeel is een constructor; de voorwaarden en uitzonderingen die de tekst noemt, zijn invoer.
- **6:193s**: vijf jaar vanaf de laatste van twee dagen: het einde van de inbreuk en de bekendheid.
- **6:193t lid 2**: de verlenging telt vanaf het einde van de gewone termijn en geldt alleen als de procedure begon voordat die voorbij was.
- **6:200**: is een deel van het belang niet goed behartigd, dan is dat een aparte waarneming.
- **6:202**: stelt de zaakwaarnemer een termijn en zwijgt de belanghebbende, dan verliest deze zijn recht niet. De wet zegt niet wat er dan gebeurt.
- **6:230i lid 2**: Verordening (EEG, Euratom) nr. 1182/71, die een termijn verlengt als hij in een weekend of op een feestdag afloopt, is niet uitgewerkt. `verschuif` in `Bedenktijd.lean` is de plek waar zij komt; zonder haar telt de dag zelf.
- **6:230m lid 1 onder l en w**: de herinnering aan de conformiteit is alleen nodig bij een zaak, onderscheidenlijk digitale inhoud.
- **6:230x lid 1 en 2**: de dag van het sluiten telt niet mee, zoals bij 6:230o. Andere lezing: "vanaf de dag waarop" telt die dag wel mee.
- **6:235 lid 1 onder b**: het hoogste van het feitelijke aantal en dat in het handelsregister telt.
- **6:236 en 6:237**: tegenover een ander dan een consument tellen de lijsten niet mee; wat zij daar voor de open norm betekenen, is een oordeel.
- **6:252 lid 2**: zonder gekozen woonplaats werkt het beding toch. "Vereist" noemt de wet alleen de akte en de inschrijving.
- **6:253 lid 2**: vallen aanvaarding en herroeping op dezelfde dag, dan gaat de aanvaarding voor.

### Breekproef op Boek 6

Op 30 december 2026 is in de rekenregels van 6:95–6:202 en 6:230a–6:260 (zonder `Verrekening.lean`, `Mededinging.lean`, `Overeenkomst.lean`, `AlgemeneVoorwaarden.lean` en `WettelijkeRente.lean`) elk getal, elke vergelijking, elke ontkenning en elke
en/of een voor een veranderd, met een script en zonder steekproef. Constructoren, docstrings en de keuze van invoer raakt die proef niet.

| Titel | Veranderingen | Eerst gemist | Na nieuwe stellingen |
|---|---|---|---|
| 1 | 143 | 28 | 0 |
| 2 | 45 | 7 | 0 |
| 3 | 327 | 57 | 1 |
| 4 | 14 | 1 | 0 |
| 5 | 361 | 69 | 2 |

De drie die overblijven, veranderen de betekenis niet: een ander gelijk gewicht in `art6_166_lid2_onderling`, een ander lid van 6:230o in `Consumentencontract.ontbonden`, en de bovengrens in `art6_250_afwijkenMag`, waar 6:260 toch al dwingend is.

## Boek 7, titel 1, 1AA, 1A en 2: koop, digitale inhoud, deeltijdgebruik en financiële zekerheid

Toestand 9 december 2026 van BWBR0005290. De bestanden staan in `Boek7/`.

| Titel en afdeling | Artikelen | Bestand |
|---|---|---|
| 1.1 Koop: algemeen | 7:1, 7:5 lid 1–3 | `Overeenkomsten.lean` |
| 1.1 Woning en registergoed | 7:2, 7:3, 7:8 (ook 7:26 lid 3–6) | `KoopWoning.lean` |
| 1.1 Prijs, consumentenkoop, dwingend recht, ongevraagd toezenden | 7:4–7:7 | `Consumentenkoop.lean` |
| 1.1 Garantie | 7:6a | `Garantie.lean` |
| 1.2 Aflevering, risico, kosten, lasten | 7:9–7:16 (ook 7:45 en 7:46, koop op proef) | `KoopAflevering.lean` |
| 1.2 Overeenstemming met de overeenkomst | 7:17–7:19 | `Conformiteit.lean` |
| 1.3 Als de verkoper tekortschiet | 7:19a–7:25 | `KoopGebreken.lean` |
| 1.4–1.7 De koper | 7:26–7:38 | `KoopKoper.lean` |
| 1.8, 1.10, 1.12 Reclame, vermogensrechten, ruil | 7:39–7:44, 7:47–7:50 | `KoopReclame.lean` |
| 1AA Digitale inhoud en digitale diensten | 7:50aa–7:50ap | `DigitaleInhoud.lean`; 7:50ad, 7:50ae en 7:50af lid 1 in `Conformiteit.lean` |
| 1A Gebruik in deeltijd | 7:50a–7:50i | `Deeltijdgebruik.lean` |
| 2 Financiëlezekerheidsovereenkomsten | 7:51–7:55 | `FinancieleZekerheid.lean` |
| 12 Aanneming van werk | 7:750–7:769 (ook 7:757a en 7:765a) | `AannemingVanWerk.lean`, zie [titel 12](#boek-7-titel-12-aanneming-van-werk) |

Bedragen zijn in centen. Open normen (verwachte eigenschappen, redelijke termijn, bekwame tijd, ernstige overlast) zijn invoer. Rechtspraak over koop is niet geraadpleegd.
Verordening (EEG, Euratom) nr. 1182/71 over termijnen, waar 7:9 lid 4 en 7:50i lid 1 naar verwijzen, is nog niet uitgewerkt: `verschuif` geeft de dag die zij aanwijst. De modellen in de bijlagen bij Richtlijn 2008/122/EG zijn niet uitgewerkt.
Welke partijen titel 2 onder c en d van 7:52 bedoelt, hangt af van art. 1:1 Wet op het financieel toezicht en art. 212a Faillissementswet, die nog geen regel hebben; het is daarom invoer.

### Om te hergebruiken bij koop

- `Conformiteitsgebrek.telt`, `Koopgebrek.magHerstel` en `Koopgebrek.tweedeTrap` voor gebreken; `LateLevering.tekortkoming` maakt van te late levering een `Tekortkoming` van Boek 6; `Koopklacht.nogMogelijk` voor klagen en verjaring.
- `halfdwingend` voor elke bepaling waarvan niet ten nadele van één partij kan worden afgeweken; `teVeelBetaald` voor wat "geldt als onverschuldigd betaald"; `koopTussenpersoonAanspreekbaar`.

### Gekozen lezingen in titel 1, 1AA en 1A

- **7:2 lid 2**: de koper kan ook al vóór de terhandstelling van de akte ontbinden. Andere lezing: pas in de drie dagen daarna. De drie dagen volgen de Algemene termijnenwet.
- **7:8 en 7:26 lid 4**: bij nieuwbouw gaat 7:8 (betalen naar voortgang) als bijzondere regel voor.
- **7:15**: een last die de koper uitdrukkelijk aanvaardde, mag er zijn, ook als zij niet was ingeschreven; lid 2 zet alleen een algemeen beding opzij.
- **7:17 lid 5 en 7:18 lid 6**: voor een gebrek volgens 7:18 is uitdrukkelijke aanvaarding nodig; dat de consument het kende, is niet genoeg.
- **7:18 lid 3**: één van de drie verweren is genoeg.
- **7:19a lid 1**: de aanmaning hoeft niet schriftelijk te zijn. Andere lezing: 6:82 geldt ook hier.
- **7:23 lid 3**: de dagen waarop de koper door opzet van de verkoper niets kon doen, komen bij de twee jaar.
- **7:44**: de dag van de opslag telt zelf niet mee, en de Algemene termijnenwet geldt voor beide termijnen.
- **7:50ac lid 1**: "onverwijld" is zonder andere afspraak de dag van het sluiten zelf.
- **7:50ag lid 2**: kende de consument het gebrek bij de levering niet en hoefde dat ook niet, dan lopen de twee jaar vanaf de dag waarop dat anders werd.
- **7:50ao lid 2**: de dag waarop de handelaar van de ontbinding hoorde, telt niet mee bij de veertien dagen.
- **7:50d lid 2 en 3**: ontbreken informatie en formulier allebei, dan telt de langste verlenging.
- **7:50h onder b 2°**: de enkele termijn is die van 7:50d lid 1, zonder de verlengingen van lid 2 en 3.

### Breekproef op titel 1, 1AA, 1A en 2

Op 30 december 2026 is in de rekenregels van deze titels, zonder `Overeenkomsten.lean`, elk getal, elke vergelijking, elke ontkenning, elke en/of en elk minimum of maximum een voor een veranderd, met een script en zonder steekproef.
Constructoren, standaardwaarden, docstrings en de keuze van invoer raakt die proef niet.

| Titel | Veranderingen | Eerst gemist | Na nieuwe stellingen |
|---|---|---|---|
| 1 (met `AannemingVanWerk.lean`) | 403 | 8 | 3 |
| 1AA | 86 | 3 | 0 |
| 1A | 92 | 4 | 1 |
| 2 | 73 | 3 | 2 |

De zes die overblijven, veranderen de uitkomst niet, bijvoorbeeld een ander niet-bestaand lid of een grens waar de rente toch nul is. De proef bracht één fout aan het licht: herstelde de verkoper op de dag zelf, dan kon de koper bij 7:21 lid 6 toch nog kosten verhalen.

## Boek 7, titel 12: aanneming van werk

Toestand 9 december 2026 van BWBR0005290. Alle 22 geldende artikelen van titel 12 staan in `Boek7/AannemingVanWerk.lean`. Het bestand volgt de titel per afdeling: 7:750–7:764 en 7:757a (afdeling 1, aanneming in het algemeen), 7:765–7:769 en 7:765a (afdeling 2, woning voor een natuurlijk persoon).

| Onderdeel | Artikelen | Opmerking |
|---|---|---|
| Aanneming, zonder regel voor 7:756 lid 3 | 7:750–7:764 | 7:756 lid 3 (de rechter bepaalt de gevolgen) is een oordeel van de rechter en heeft geen regel; de docstring zegt dat. |
| Woning voor een natuurlijk persoon | 7:765, 7:765a, 7:766, 7:767, 7:768, 7:769 | Depot, termijnen en bouwwaarschuwing. |

Gekoppeld aan andere regelingen: de koop (`Overeenkomsten`, 7:400 en 7:1), de oorzaak en verjaring van Boek 6 en Boek 3 (6:75–6:77, 3:320), de schuldeisersverzuim- en opschortingsregel van 6:262, `ElektronischContracteren` (6:227a) en de Algemene termijnenwet (art. 1–4) voor de termijnen van hoogstens drie maanden in 7:768 en 7:766. Voor 7:761 lid 3 is het mechanisme van 3:320 uit `Verlenging.verleng` gehaald als `verlengTijdvak`, dat voor elk tijdvak geldt. `Verlenging.verleng` gebruikt het nu zelf; het gedrag voor de bestaande gronden van 3:321 is hetzelfde.

Gekozen lezingen (in de moduledoc, met de andere lezing erbij):
- **7:752 lid 2**: de meewerkplicht is een eigen plicht; wie haar schendt, houdt de hogere prijs na een tijdige waarschuwing.
- **7:758 lid 1**: wie niet op tijd keurt en aanvaardt of met aanwijzing weigert, heeft stilzwijgend aanvaard; zwijgen dus ook.
- **7:758 lid 4**: een niet-toegestane afwijking is vernietigbaar, zoals bij `halfdwingend`.
- **7:761 lid 3**: de verlenging geldt ook voor de termijn van lid 2, en alleen als de vordering tijdens het onderzoek of herstel zou verjaren.
- **7:762**: ook wat alleen de uitvoerder wist en verzweeg, telt; het beding is vernietigbaar (3:40 lid 2).
- **7:764 lid 2**: bij werkelijke kosten telt de besparing niet af; de optelling van de grondslagen is een leeskeuze.
- **7:766 lid 2**: een nieuwe overeenkomst op de dag van de ontbinding geeft geen tweede bedenktijd, zoals bij 7:2 lid 2.
- **7:767**: "althans bij benadering" is exact gemodelleerd; het teveel is het verschil met het maximum van voortgang en waarde.
- **7:768**: de termijnen van twee en drie maanden lopen via de Algemene termijnenwet (`art7_768_einddag`).

Open: 7:756 lid 3 (oordeel van de rechter, geen regel); 7:760 "voor zover" (niet gekwantificeerd); de hoogte van de vergoeding van 7:763.

### Nagekeken

Op 31 december 2026 opnieuw nagekeken, 7:750 tot en met 7:769, elk lid, door een agent die de regels niet schreef. Eerdere lezingen hadden veertien echte
fouten gemist. Hersteld, met een stelling die de fout had gevangen:

- **7:751**: bij uitbesteding telde de eigen fout van de aannemer niet meer (`art7_751_onderaannemer`).
- **7:752 lid 2 en 3**: niet meewerken kostte de aannemer zijn prijs, en lid 3 ging over de duur in plaats van de prijs (`art7_752_richtprijs`).
- **7:754 lid 2 en 7:758 lid 4**: de bescherming gold ook buiten bouwwerken (`art7_754_bouw`, `art7_758_lid4_bouw`).
- **7:756 lid 2**: de aannemer kon ontbinden zonder dat hij verhinderd was (`art7_756_voorOplevering`).
- **7:757 lid 1**: het evenredige deel kon hoger zijn dan de prijs (`art7_757_verlies`).
- **7:758 lid 1**: omgekeerd: zwijgen was geen aanvaarding, en tijdig weigeren met aanwijzing wel (`art7_758_lid1_zwijgen`).
- **7:761 lid 1**: de verjaring kon vóór het protest beginnen (`art7_761_termijnen`).
- **7:761 lid 3**: ook een termijn die na het onderzoek afliep, werd verlengd (`art7_761_lid3`).
- **7:762**: wat alleen de uitvoerder wist, telde niet (`art7_762_verzwijging`).
- **7:764**: bij gedeeltelijke opzegging rekende de regel met een deelprijs in plaats van de prijs voor het hele werk (`art7_764_opzeggen`).
- **7:765**: een woning die deels in natura wordt betaald viel buiten afdeling 2 (`art7_765_scope`).
- **7:765a lid 1**: de wijze van dekking ontbrak (`art7_765a_informatie`).
- **7:766 lid 2**: dezelfde dag opnieuw tekenen gaf een tweede bedenktijd (`art7_766_lid2_zelfdeDag`).
- **7:768 lid 3**: wie wilde opschorten maar nog geen bedrag noemde, verloor het hele depot (`art7_768_vijfProcent`).

Breekproef na het herstel: 167 van 168 veranderingen gevangen. De gemiste (7:768 lid 5, `tot ≤ vanaf` wordt `<`) verandert de uitkomst
niet: de rente over nul dagen is nul.

De herstelde regels zijn daarna nog eens gelezen; dat gaf één fout in het herstel (7:752 lid 3: de afgesproken prijs telt, niet een redelijke), ook
hersteld. Die laatste wijzigingen zijn niet nog eens door een ander gelezen.

Niet gecontroleerd: de feestdagen van de Algemene termijnenwet; rechtspraak over titel 12.

## Boek 7, titel 14: borgtocht

Toestand 9 december 2026 van BWBR0005290. Alle 21 artikelen van titel 14 (7:850–7:870) staan in `Boek7/Borgtocht.lean`, in drie afdelingen: 7:850–7:856 (algemene bepalingen), 7:857–7:864 (borgtocht buiten beroep of bedrijf) en 7:865–7:870 (gevolgen tussen hoofdschuldenaar, borg en borgen).

Gekoppeld aan Boek 6: de hoofdelijkheid (6:6, 6:7 lid 2, 6:9 lid 1–2 voor 7:850 lid 3), het verhaal en de bijdrage (6:10, 6:12 en 6:152, voor 7:862, 7:866 en 7:869), de verweren (6:11), de verzuimregels (6:61, 6:81–6:83) en de rente (6:119) voor 7:856 en 7:866. Het verweer van de verjaring hangt aan Boek 3 (3:51 lid 3, de vernietiging). Art. 6:154 zelf heeft hier geen koppeling.

Gekozen lezingen (in de moduledoc of de kop van elke afdeling, met de andere lezing erbij):
- **7:855 lid 1**: "tekort geschoten" is de tekortkoming van 6:74, niet de vervroegde van 6:80 lid 1.
- **7:855 lid 2**: de borg moet de mededeling uiterlijk hebben op de dag waarop de ingebrekestelling werkt. Andere lezing: de verzending telt.
- **7:856 lid 1**: de borg betaalt rente over zijn eigen verzuim en over dat van de hoofdschuldenaar krachtens 6:83 onder b, elk van begin tot einde, ook als het er meer zijn (`Tekortkoming.verzuimtijdvakken`).
- **7:858 tot en met 7:862**: gelden alleen binnen 7:857; elke regel vraagt die uitkomst (`scope`), behalve 7:861 lid 2.
- **7:858 lid 2**: "ongeacht dit maximum" is gelezen als "ook als er een maximum is"; de andere lezing (ook bij nietigheid) staat erbij.
- **7:861 lid 1 onder b**: de vijfde verjaardag telt mee. Andere lezing: de dag erna. De Algemene termijnenwet geldt niet voor termijnen van jaren.
- **7:864 lid 1, tweede zin**: de opzegging volgt dezelfde "indien" als de eerste zin (de naaste lezing); de andere lezing (de tweede zin staat op zichzelf) staat erbij.
- **7:866 lid 1**: "de hele schuld" is hoofdsom, rente en kosten samen; de andere lezing (de grens alleen op de hoofdsom) staat erbij.
- **7:866 lid 2**: alleen verzuim door omstandigheden die de borg persoonlijk betreffen, sluit verhaal van rente uit.
- **7:866 lid 3**: de borg verhaalt op elk van de hoofdelijke hoofdschuldenaren het volle verhaalbare bedrag; de aandeelgrens geldt niet voor die tak.
- **7:868**: de aanspreekvoorwaarde ("krachtens 6:10 aangesproken") is invoer. Een afwijkende regel uit 6:11 lid 4 vervangt de leden 1–3, niet de aanspreekvoorwaarde.
- **7:869 lid 3**: het openstaande bedrag is `bijgedragen − teruggehaald`; de andere lezing (het volle bijgedragene) staat erbij.

Open punten (niet opgelost):
- 7:866 lid 2 (kosten): `art7_866_lid2_kostenVerhaalbaar` rekent met "deel = schuld" en houdt geen rekening met het aandeel. Bij meerdere hoofdschuldenaren kan dat afwijken van 6:10 lid 3. Niet getoetst.
- 7:868: lid 3 van 6:11 geldt niet, dus `betalerKonVerjaringInroepen` staat vast op `true` en doet er niet toe.
- 7:862 onder b: `art6_154_geschonden` (Boek 6) kent alleen de subrogatie van 6:150, niet die van een borg krachtens 6:12; de twee zijn niet gekoppeld.

### Nagekeken

Op 31 december 2026 opnieuw nagekeken, 7:850 tot en met 7:870, elk lid, door een agent die de regels niet schreef. Eerdere lezingen hadden twaalf echte
fouten gemist. Hersteld, met een stelling die de fout had gevangen:

- **7:852 lid 3**: de borg mocht al opschorten als de hoofdschuldenaar het mocht maar niet deed (`art7_852_lid3_meeOpschorten`).
- **7:854**: de schade door te late nakoming viel weg zodra alsnog was nagekomen (`art7_854_schade`).
- **7:855 lid 1**: na een te late nakoming kon de borg nergens meer op worden aangesproken (`art7_855_lid1_tekort`).
- **7:855 lid 2**: wie de borg een dag eerder inlichtte, voldeed niet (`art7_855_lid2_mededeling`).
- **7:856 lid 1**: de rente liep door nadat het verzuim voorbij was (`art7_856_lid1_einde`).
- **7:858 tot en met 7:862**: de bescherming gold ook voor een bank of bv (`art7_858_bank`, `art7_859_bewijs`, `art7_860_zwaarder`, `art7_862_a_lijst`).
- **7:858 lid 1**: een afgesproken maximum telde niet bij een vast bedrag (`art7_858_lid1_maximum`).
- **7:859 lid 1**: "tegenover de borg" ontbrak (`art7_859_bewijs`).
- **7:861 lid 3**: de borg stond ook in voor schade waarvoor de hoofdschuldenaar niet aansprakelijk is (`art7_861_lid3_voorkombaar`).
- **7:862 onder b**: een gewone borg had de bescherming van 6:154 niet (`art7_862_b_subrogatie`).
- **7:864 lid 1, tweede zin**: van 7:861 was alleen lid 1 toegepast (`art7_864_lid1_als861`).
- **7:866 lid 2**: elk eigen verzuim sloot verhaal van rente uit (`art7_866_lid2_persoonlijk`).

Breekproef na het herstel: 132 van 140 veranderingen gevangen. De acht gemiste veranderen geen uitkomst: het zijn argumenten die 6:6, 6:10 en
6:11 in deze gevallen niet gebruiken, en de vraag of een verzuim op zijn eerste dag al voorbij kan zijn (dan is het er niet).

De herstelde regels zijn daarna nog eens gelezen; dat gaf vier fouten in het herstel (7:854, 7:855 lid 1, 7:856 lid 1 en 7:858 lid 2), ook hersteld.
Die laatste wijzigingen zijn niet nog eens door een ander gelezen.

Niet gecontroleerd: de rechtspraak over titel 14 en de rekenkern van 6:119.

## Boek 7, titel 15: vaststellingsovereenkomst

Toestand 9 december 2026 van BWBR0005290. Alle 11 artikelen van titel 15 (7:900–7:910) staan in `Boek7/Vaststelling.lean`. Vanaf de moduledoc staan de gekozen lezingen en de open punten.

Gekoppeld: de geldigheid en de gebreken van een rechtshandeling (Boek 3, 3:40 en 3:44 voor 7:902 en 7:908, 3:319 voor de verjaring van 7:907), het besluit van Boek 2 (2:15, `Besluitgebreken`, voor 7:906 lid 3), de ontbinding (Boek 6, 6:267, voor 7:905), de hoofdelijkheid en het bijdrageverhaal (6:6, 6:14, voor 7:910), en de dwaling (6:228). Verwijzing naar art. 1017 Rv lid 3 (de aankondiging voor 7:908 lid 2) is `vereist`.

Verkeerde verwijzing in de wet: 7:908 lid 2 en 3 verwijzen naar de persoon "onder f" van 7:907 lid 2. Die staat onder g; onder f gaat over de wijze van vaststelling. De stellingen dragen een `verkeerdeVerwijzing`; zie `BEVINDINGEN.md`.

Gekozen lezingen (in de moduledoc, met de andere lezing erbij), o.a.:
- **7:903**: "inmiddels" is vóór de dag van vaststelling; op die dag telt het niet.
- **7:907 lid 5 onder b**: een termijn zonder mededeling begint niets.
- **7:907 lid 5 en 3:319 lid 2**: de nieuwe termijn maakt de verjaring nooit vroeger dan zonder stuiting.
- **7:907 lid 6**: de dag erna is de eerste dag, zoals in Boek 3; een aanspraak op de bekendheidsdag zelf telt mee.
- **7:907 lid 8**: "in behandeling" telt de dag van het verzoek mee.
- **7:908 lid 2**: de mededeling telt van de dag van de aankondiging tot en met de laatste dag van de termijn.
- **7:908 lid 3**: de zes maanden lopen vanaf de dag van stellen, niet vanaf de bekendheid.
- **7:909 lid 5**: opschorten kan bij redelijke twijfel over het bedrag, ook vóór vaststaat dat het totaal te hoog is.
- **7:910 lid 2**: de eerste grond van afwijzing geldt voor een verzoek om het gehele restant, de tweede voor een deel.

Open punten (niet uitgewerkt): de gevolgen van de vaststelling voor partijen en gerechtigden; de inhoud van een aanvulling door de rechter (907 lid 4), de deskundigen (910 lid 2) en de afwijkende vermindering (909 lid 5, tweede zin); de opzegprocedure van 908 lid 4 en de dag van bereiking van de mededeling (invoer). De bedreiging in 908 lid 5 blijft open.

### Nagekeken

Op 31 december 2026 opnieuw nagekeken, 7:900 tot en met 7:910, elk lid, door een agent die de regels niet schreef. Eerdere lezingen hadden tien echte
fouten in negen leden of zinnen gemist. Hersteld, met een stelling die de fout had gevangen:

- **7:901 lid 1**: de vormeisen van de beoogde handeling telden niet mee (`art7_901_lid1_vereisten`).
- **7:905**: ook een gedeeltelijke ontbinding die de beslissing niet raakt, moest via de rechter (`art7_905_stel`).
- **7:907 lid 5**: een al verjaarde vordering herleefde door het verzoek, en een langere termijn werd korter (`art7_907_lid5_grenzen`).
- **7:907 lid 6**: het recht was al vervallen terwijl de termijn nog liep (`art7_907_lid6_termijn`).
- **7:908 lid 1**: wie op tijd was uitgestapt, bleef partij (`art7_908_lid1_stel`).
- **7:908 lid 2 en 3**: een mededeling op de dag van de aankondiging of van de bekendheid telde niet (`art7_908_lid2_stel`, `art7_908_lid3_stel`).
- **7:909 lid 5, tweede zin**: ook zonder overschrijding was er geen uitkomst (`art7_909_lid5_stel`).
- **7:909 lid 5, derde zin**: opschorten kon pas als vaststond dat het totaal te hoog was (`art7_909_lid5_twijfel`).
- **7:910 lid 2**: één van meer betalers kon alleen om het restant vragen (`art7_910_lid2_stel`).

Toegevoegd: de vervanging door de rechter bij 7:906 lid 2 (`art7_906_lid2_rechter`) en de mededeling van 7:908 lid 3, derde zin.

Breekproef na het herstel: 135 van 135 veranderingen gevangen.

Niet gecontroleerd: de rekenkern van `evenredig` (Boek 3).

## Boek 7, titel 2A tot en met 2D en titel 3: krediet, geldlening, pandbelening en schenking

Toestand 9 december 2026 van BWBR0005290. De bestanden staan in `Boek7/`.

| Titel en afdeling | Artikelen | Bestand |
|---|---|---|
| 2A.1 Wat consumentenkrediet is, reclame, kosten, bemiddelaars, dwingend recht | 7:57–7:60, 7:71–7:73 | `Consumentenkrediet.lean` |
| 2A.1 Contract, wijzigen, opzeggen, rood staan, respijt | 7:61–7:65, 7:70, 7:70a | `KredietVerloop.lean` |
| 2A.1 Bedenktijd, gelieerde koop, vervroegd aflossen, overdracht | 7:66–7:69 | `KredietOntbinden.lean` |
| 2A.2 Maximale rente, verboden bedingen, zekerheid | 7:74–7:83 | `Kredietbescherming.lean` |
| 2B.1 Goederenkrediet en huurkoop van roerende zaken | 7:84–7:100 | `Goederenkrediet.lean` |
| 2B.2 Huurkoop van onroerende zaken en woonruimte | 7:101–7:117 | `HuurkoopOnroerend.lean` |
| 2B.3 Consumentenkrediet voor een woning | 7:118–7:128c | `Woningkrediet.lean` |
| 2C Geldlening | 7:129a–7:129f; 7:129 in `Overeenkomsten.lean` | `Geldlening.lean` |
| 2D Pandbelening | 7:130–7:140 | `Pandbelening.lean` |
| 3 Schenking | 7:176–7:188; 7:175 en 7:186 lid 2 in `Overeenkomsten.lean` | `Schenking.lean` |

Bedragen zijn in centen, percentages in honderdsten van een procent. Rechtspraak over krediet is niet geraadpleegd.
De hoogste rente komt uit het [Besluit kredietvergoeding](../BesluitKredietvergoeding/README.md) en het [Besluit vaststelling wettelijke rente](../BesluitWettelijkeRente/README.md), de reclame-eisen uit
[Richtlijn 2008/48/EG](../../Europa/RichtlijnConsumentenkrediet/README.md). Het maximum van een pandhuis komt uit het [Besluit percentage pandbeleningsvergoeding](../BesluitPandbeleningsvergoeding/README.md), de reclame voor hypotheken uit [Richtlijn 2014/17/EU](../../Europa/RichtlijnHypothecairKrediet/README.md).
De bijstandsnormen (Participatiewet 21), de vergoeding van bemiddelaars (Wft 4:74) en de uitkeringen van art. 475c Rv zijn nog invoer.

### Om te hergebruiken bij krediet

- `Krediet.regime` en `Kredietregime.geldt` zeggen welke artikelen van titel 2A gelden; `Aankoopfinanciering.gelieerd` en `.commercieleEenheid` of koop en krediet bij elkaar horen.
- `Rentewijziging`, `Wijzigingsbericht`, `Invordering` en `Verweermiddel.tegenKredietverkrijger` gelden voor consumentenkrediet en woningkrediet; `kredietVoorrang` voor de samenloop van titels.
- `Begunstiging.alsGift` geeft een levensverzekering door aan de legitieme (4:65–4:67) en `Begunstiging.isGift` aan 4:126; `Schenkingsbewind` rekent met het testamentaire bewind van Boek 4.
- `Goederenkrediet.isGoederenkrediet` voor art. 1:88, `verrekeningNaOntbinding` en `kredietnemerHoudtZaak` na ontbinding, `Goed.gewoneRoerendeZaak` voor "een roerende zaak, niet zijnde een registergoed".

### Gekozen lezingen in titel 2A tot en met 3

- **7:57 lid 1 onder t**: "Richtlijn" is gelezen als Richtlijn 2008/48/EG, zoals er staat. Andere lezing: sinds 20 november 2026 de overeenkomstige bepalingen van Richtlijn (EU) 2023/2225 (art. 47 daarvan). Voor reclame zou dan art. 8 van die richtlijn gelden.
- **7:58 lid 3 en 7:75**: afdeling 2 (maximale rente en verboden bedingen) geldt ook voor rood staan op verzoek, omdat 7:75 zegt dat zij "voorts" geldt. Andere lezing: "uitsluitend" in 7:58 lid 3 sluit haar uit.
- **7:61 en 7:66 lid 1**: elk onderdeel dat in het contract ontbreekt, houdt de bedenktijd open. Andere lezing: alleen een gebrek dat voor de beslissing van de consument telt.
- **7:65 lid 1**: een te lange opzegtermijn telt voor een maand; het beding is niet helemaal weg.
- **7:66 lid 1 en 3**: de termijnen van veertien en dertig kalenderdagen volgen de Algemene termijnenwet.
- **7:77 en 7:78**: "niet zijn toegelaten" maakt een beding vernietigbaar, omdat de regel alleen de consument beschermt (3:40 lid 2).
- **7:80 lid 2 en 7:81 lid 2**: bij precies drie vierde afgelost is het pand op de uitkering weg, maar kan de zaak nog worden opgeëist.
- **7:86 lid 1**: zonder papier of duurzame drager is goederenkrediet nietig (3:39). De wet noemt geen ander gevolg.
- **7:95 lid 1**: de veertien dagen volgen de Algemene termijnenwet.
- **7:114 lid 1 en 3**: een mondelinge volmacht is nietig (3:39); ontbreekt alleen de notariële akte, dan is de overeenkomst vernietigbaar, omdat lid 3 dat zegt.
- **7:116 lid 3 en 7:128a lid 1**: "tenzij" slaat op de termijn van twee maanden én op de uitnodiging tot overleg. De ingebrekestelling van 7:116 lid 2 blijft altijd nodig.
- **7:122 lid 5**: de veertien dagen van het bindende aanbod volgen de Algemene termijnenwet, en de kredietgever kan het in die tijd niet herroepen (6:219).
- **7:128 lid 2**: het nieuwe termijnbedrag moet persoonlijk worden gemeld, ook als de rente een referentierente volgt.
- **7:129e**: de zes weken volgen de Algemene termijnenwet en gelden als een bepaalde termijn: daarna is de lener zonder aanmaning in verzuim (6:83 onder a).
- **7:137**: een te hoge vergoeding telt voor het maximum; de rest is niet verschuldigd.
- **7:180**: de dertig jaar van 4:140 tellen vanaf het overlijden van de schenker. Andere lezing: vanaf de schenking.
- **7:181 lid 2**: de drie uitzonderingen zijn gelezen als die van 4:56 lid 2–4, die bijna gelijk luiden.
- **7:188 lid 3**: "in de eerste plaats" betekent dat de inhouding geheel van het giftdeel af gaat, ook als de begunstiging maar deels een gift is.

### Breekproef op titel 2A tot en met 3

Op 30 december 2026 is in de rekenregels van de tien bestanden, zonder `Overeenkomsten.lean`, elk getal, elke vergelijking, elke ontkenning, elke en/of en elk minimum of maximum een voor een veranderd, met een script en zonder steekproef.
Per verandering zijn alleen de stellingen gecontroleerd die van de veranderde regel kunnen afhangen. Constructoren, standaardwaarden, docstrings en de keuze van invoer raakt die proef niet, en de besluiten en richtlijnen zijn niet meegenomen.

| Titel | Veranderingen | Eerst gemist | Na nieuwe stellingen |
|---|---|---|---|
| 2A | 264 | 5 | 1 |
| 2B | 247 | 8 | 2 |
| 2C | 14 | 0 | 0 |
| 2D | 53 | 1 | 0 |
| 3 | 71 | 2 | 2 |

De vijf die overblijven, veranderen de uitkomst niet: zij raken een argument dat voor dat geval niet meetelt, of een grens die de regel ernaast al dekt.

## Boek 7, titel 4: huur

Toestand 9 december 2026 van BWBR0005290. De bestanden staan in `Boek7/`.

| Afdeling | Artikelen | Bestand |
|---|---|---|
| 1 Algemeen | 7:201, 7:202 | `HuurEnPacht.lean` (7:201 lid 1 en 3), `HuurGebreken.lean` |
| 2 Verplichtingen van de verhuurder | 7:203–7:211 | `HuurGebreken.lean` (ook 7:241) |
| 3 Verplichtingen van de huurder | 7:212–7:225 | `HuurHuurder.lean` (ook 7:244) |
| 4 Overgang en einde | 7:226–7:231 | `HuurOvergang.lean` |
| 5 Woonruimte, algemeen | 7:232–7:245 | `Woonruimte.lean`; 7:233 en 7:234 in `Verhuurobject.lean` |
| 5 Huurprijzen | 7:246–7:257 | `Huurprijs.lean` (ook alle verzoeken aan de huurcommissie: `Huurcommissieverzoek`) |
| 5 Servicekosten, waarborgsom, na de huurcommissie | 7:258–7:265 | `Servicekosten.lean` |
| 5 Medehuur en voortzetting | 7:266–7:270b | `Medehuur.lean` (ook 7:307) |
| 5 Opzeggingsgronden | 7:274–7:274g | `HuurOpzeggingsgronden.lean` (ook 7:280 en 7:298) |
| 5 Einde van de huur van woonruimte | 7:271–7:273, 7:275–7:282 | `HuurEindeWoonruimte.lean` (ook 7:299 en 7:306) |
| 6 Bedrijfsruimte | 7:290–7:310 | `HuurBedrijfsruimte.lean`; 7:290 lid 2 in `Verhuurobject.lean` |
| 2–5 Wat partijen niet mogen afspreken | 7:209, 7:215 lid 6, 7:226 lid 4, 7:230a lid 9, 7:231 lid 3, 7:242 | `HuurAfwijken.lean` |

Bedragen zijn in centen, tenzij er euro staat. Open normen (goed huurder, redelijke bezwaren, redelijk voorstel, dringend) zijn invoer. Rechtspraak over huur is niet geraadpleegd.

[`Samenhang/HuurNaErfpacht.lean`](Samenhang/HuurNaErfpacht.lean) koppelt 5:94 lid 4 en 3:217 lid 5 aan 7:269 en 7:271–7:277.

Van de 122 geldende artikelen hebben er 121 een regel. Art. 7:245 niet; het zegt alleen dat de Uitvoeringswet huurprijzen woonruimte nadere regels geeft.

Welke regels over de huurprijs gelden, hangt af van `Huurprijsgeval.regime` (gereguleerd, middelduur, vrije sector of ligplaats) en `Huurprijsbepaling.geldt`. Van de
[Uitvoeringswet huurprijzen woonruimte](../UitvoeringswetHuurprijzenWoonruimte/README.md), de [Wet op de huurtoeslag](../WetOpDeHuurtoeslag/README.md) en de
[Huisvestingswet 2014](../Huisvestingswet2014/README.md) staat alleen in Lean wat hier voor nodig was. Nog niet in Lean, en dus invoer: de maximale huurverhoging, de
liberalisatiegrens, het puntenstelsel, de besluiten over kleine herstellingen (7:240), gebreken (7:241) en servicekosten (7:237 lid 3), en de ministeriële regelingen over verhuiskosten, huurdersgegevens en servicekostenbedragen.

Nagekeken op 30 december 2026, door de schrijver zelf en dus niet onafhankelijk: 20 met `shuf` getrokken artikelen (7:204, 7:210, 7:212, 7:215, 7:218, 7:221, 7:222, 7:225, 7:228, 7:232, 7:236, 7:246, 7:247b, 7:248, 7:249, 7:250, 7:252,
7:252a, 7:304 en 7:309) naast de officiële tekst: geen fouten; 7:246 kreeg een eigen regel. Breekproef: alle 999 veranderingen die het script kon maken (een getal, teken, voorwaarde of `true`/`false`) in 239 regels. 937 werden meteen gevangen, 62 niet. Na nieuwe
stellingen zijn die 62 opnieuw geprobeerd: 47 gevangen, 15 niet. Die 15 veranderen de betekenis niet: gelijkwaardige formules, een leeg tijdvak en voorbeeldconstanten.

### Gekozen lezingen in titel 4

- **Termijnen**: een termijn van hoogstens drie maanden om iets te vragen of te antwoorden, volgt de Algemene termijnenwet en eindigt dus nooit op een zondag. Voor opzegtermijnen geldt dat niet.
- **7:204 lid 2**: door het woord "andere" telt ook een staat van de zaak die aan de huurder is toe te rekenen niet als gebrek. Voor het herstel maakt dat niet uit (`art7_204_lezing`).
- **7:207 lid 1**: van melding en bekendheid telt de vroegste dag; de dag van het herstel telt niet mee.
- **7:215 lid 2**: "dan wel" is "of": de verhuurder moet al toestemmen als de verandering de verhuurbaarheid niet schaadt of de waarde niet drukt. Andere lezing: beide eisen.
- **7:215 lid 3**: de hypotheekhouder moet altijd worden opgeroepen, ook als de verhuurder zelf eigenaar is.
- **7:220 lid 3**: gaat de huurder na de kennisgeving niet binnen acht weken naar de rechter, dan staat het vermoeden dat het voorstel redelijk is, vast.
- **7:226 lid 1**: wat op de dag van de overgang zelf opeisbaar wordt, blijft bij de oude verhuurder ("daarna").
- **7:231 lid 2**: het pand moet op de dag van de ontbinding nog gesloten zijn bij art. 174a Gemeentewet en art. 13b Opiumwet. Andere lezing: ook daarna kan nog worden ontbonden.
- **7:232 lid 3**: de proeftijd bij een hospita eindigt op de dag die negen maanden na de ingang ligt; die dag zelf telt al niet meer mee.
- **7:247 en 7:247b**: een dure woning met weinig punten voldoet aan beide omschrijvingen; hier gaat de vrije sector voor.
- **7:252b lid 1**: het inkomen moet zijn gedaald tot de grens die bij de eerdere verhoging hoorde ("dan wel").
- **7:255 lid 1**: het maximum van het puntenstelsel begrenst de verhoging, maar verlaagt een al hogere huur niet.
- **7:260 lid 3**: het formulier is alleen nodig als de verhuurder zelf het verzoek doet.
- **7:267 lid 6**: de vroegere medehuurder mag de eerste acht weken blijven, ook zonder dat hij al een vordering instelde.
- **7:271 lid 5**: staat er naast een ongeldige ook een wettelijke grond in de opzegging, dan is zij niet nietig.
- **7:271 lid 7**: het omzetten naar de eerste goede dag geldt ook voor een huur voor onbepaalde tijd, al noemt het lid alleen lid 1 en niet lid 3. Naar de letter geneest het ook een opzegging die niet aangetekend was.
- **7:232 lid 3 en 7:272**: zegt een hospita in de proeftijd op, dan eindigt de huur op de opgezegde dag, ook als die na de negen maanden ligt.
- **7:274 lid 7 onder b en c**: de drie maanden worden teruggeteld vanaf het einde van de afgesproken termijn; de twee jaar worden gemeten op de dag van de opzegging.
- **7:300 lid 3**: na een huur van tien jaar of langer gelden de ruimere gronden van 7:296 lid 3 en 4.
- **5:94 lid 4 en 3:217 lid 5**: tijdens de proeftijd bij een hospita is er geen bescherming.
- **7:244**: de huurder van een zelfstandige woning mag een deel onderverhuren zonder het voorbehoud van redelijke bezwaren uit 7:221.

## Boeken 2, 6, 7 en 10: overige regels en definities

Op 29 december 2026 zijn de artikelen uitgewerkt waar andere regelingen met `vereist` om vroegen, en daarnaast 25 definities. Boek 2 en Boek 6 hebben daarnaast de hieronder beschreven thematische uitwerkingen.

| Bestand | Artikelen | Gebruikt door |
|---|---|---|
| `Boek2/Rechtsvormen.lean` | 2:3, 2:53, 2:64, 2:175 | titel 9 en de Wet op de ondernemingsraden |
| `Boek2/Groep.lean` | 2:24a–2:24d | – |
| `Boek2/VerbodenRechtspersoon.lean` | 2:20 | Wetboek van Strafrecht 140 en 184a |
| `Boek2/Jaarrekening.lean` | 2:360–2:362, 2:392, 2:393, 2:396–2:398, 2:405 | Awb, Gemeentewet, Provinciewet, Waterschapswet, Wet RO, Wet op de ondernemingsraden |
| `Boek6/Verbintenissen.lean` | 6:1–6:14 | 3:322, 6:60 en 6:127 |
| `Boek6/VoorwaardenEnKeuze.lean` | 6:15–6:29 | 3:38, 3:120–3:124, 3:170 en 6:203 |
| `Boek6/Nakoming.lean` | 6:30–6:51 | 6:52, 6:73 en 6:203 |
| `Boek6/OnverschuldigdeBetaling.lean` | 6:203–6:211 | 3:84, 3:120–3:124 en 6:276 |
| `Boek6/Tekortkoming.lean` | 6:64, 6:74–6:90 | Awb 4:97, Besluit vergoeding incassokosten 1, 3:84, 3:248, 3:268 en 6:212 |
| `Boek6/Schuldeisersverzuim.lean` | 6:52–6:63 en 6:262–6:264 | `Tekortkoming.lean` |
| `Boek6/Boetebeding.lean` | 6:91–6:94 | – |
| `Boek6/Inbewaringstelling.lean` | 6:65–6:73 | 3:307, 6:60–6:63 en 6:119 |
| `Boek6/Verrijking.lean` | 6:212 | 6:78 en 6:273 |
| `Boek6/Ontbinding.lean` | 6:265–6:279 | 3:120–3:124, 3:311 en 6:78 |
| `Boek6/AanbodEnAanvaarding.lean` | 6:213 lid 2, 6:214–6:227, 6:228–6:230 | 3:37 en Boek 3, titel 2 |
| `Boek6/ElektronischContracteren.lean` | 6:227a lid 2, 6:227b en 6:227c | 3:15d en 6:227a lid 1 |
| `Boek6/ElektronischeVorm.lean` | 6:227a lid 1 | 1:15, 3:258, 6:267 |
| `Boek6/WettelijkeRente.lean` | 6:119, 6:119a, 6:120 lid 1, 6:125 | Awb 4:98 |
| `Boek6/Verrekening.lean` | 6:127, 6:129 lid 1 en 2 | Awb 4:93 |
| `Boek6/SchadeVanNaasten.lean` | 6:107, 6:108 | Wetboek van Strafvordering 51f |
| `Boek6/Mededinging.lean` | 6:193k | Wetboek van Burgerlijke Rechtsvordering 161a |
| `Boek6/Overeenkomst.lean` | 6:193a, 6:213, 6:230g, 6:261 | – |
| `Boek7/Overeenkomsten.lean` | 7:1, 7:5, 7:129, 7:175, 7:186, 7:400, 7:610, 7:690 | titel 2C en 3, Grondwet 19, Wet op de ondernemingsraden 1 |
| `Boek7/Verhuurobject.lean` | 7:233, 7:234, 7:290 | – |
| `Boek7/Behandeling.lean` | 7:446, 7:457, 7:464 | Arbeidsomstandighedenwet 14 |
| `Boek7/ZiekteEnOntslag.lean` | 7:658a, 7:677, 7:678 | Arbeidsomstandighedenwet 4, Wiv 2017 34 en 103, Wet Nationale ombudsman 11 |
| `Boek10/Partnerschap.lean` | 10:61, 10:62 | Rijkswet op het Nederlanderschap 1 |
| `Boek10/Adoptie.lean` | 10:108, 10:109, 10:111 | Rijkswet op het Nederlanderschap 5b |
| `Boek10/Corporatie.lean` | 10:122 | Wetboek van Strafrecht 140 |

Bij art. 6:52 blijft het oordeel over voldoende samenhang invoer. De voorbeelden van lid 2 zijn daarbij geen dwingende criteria.
Bij art. 6:67 worden wettelijke consignatie en de plaats en het beroep van de bewaarder meegegeven. De overige regels over
gerechtelijke bewaring zijn hier nog niet uitgewerkt. Art. 6:90 koppelt het behoud van rechten bij noodverkoop aan schadeplichtigheid.
De rangschikking uit art. 6:43 laat een eventuele afrondingsrest bij evenredige toerekening afzonderlijk zien.
Bij 6:278 werken bijbetalingen met positieve oorspronkelijke waarden en ronden ze naar boven af op hele centen.
Of een termijn redelijk is, een tekortkoming ernstig genoeg of klagen op tijd, is invoer. Rechtspraak over deze artikelen is niet geraadpleegd.

`Samenhang/VerzuimEnUitwinning.lean` verbindt het verzuim met de verkoop van pand en hypotheek. [`Scenarios/KeukenKomtNiet.lean`](Scenarios/KeukenKomtNiet.lean) volgt een koper van streefdatum tot ontbinding.
[`Samenhang/HoofdelijkeBestuurders.lean`](Samenhang/HoofdelijkeBestuurders.lean) verbindt art. 2:11 met het recht op
nakoming voor het geheel uit art. 6:7.

Vaak is maar een deel van het artikel uitgewerkt; welke leden, zegt het bestand. Van 6:193a, 6:184a en 6:230g is een begrip dat alleen naar een andere regeling verwijst, geen eigen regel.

### Gekozen lezingen in deze boeken

- **2:360 lid 3, 2:396 en 2:397**: een grens werkt pas na twee jaar op rij, in beide richtingen. In de eerste twee boekjaren telt de eerste balansdatum (2:398 lid 1). Groepscijfers (2:396 lid 2) zijn al
  meegeteld met de in 2:408 geregelde uitzondering.
- **2:405**: het model van de gewone consolidatie verlangt alle in aanmerking komende maatschappijen. Art. 2:407 en 2:408 bepalen wanneer gegevens of consolidatie achterwege mogen blijven.
- **6:61**: verzuim van de schuldeiser maakt een ingebrekestelling of termijn van daarvoor onwerkzaam; daarna moet de schuldenaar opnieuw in gebreke worden gesteld. Andere lezing: het verzuim herleeft.
- **6:80**: is het tekort vooraf duidelijk, dan is voor schadevergoeding, omzetting en ontbinding geen verzuim nodig. Vertragingsschade en het risico van 6:84 volgen de oorspronkelijke leverdatum (lid 2).
- **6:81**: het verzuim begint op de dag na de laatste dag van de termijn. Op de dag van nakoming is het voorbij.
- **6:82**: een aanmaning met een te korte termijn geeft geen verzuim. De wet zegt dat niet uitdrukkelijk; wat de rechtspraak ervan maakt, is niet nagegaan.
- **6:94 lid 2**: de rechter vult een boete aan tot hoogstens de schade.
- **6:269**: een aanbod tot nakoming op de dag van de vordering zelf is nog op tijd.
- **6:270**: bij gelijke delen, naar boven afgerond op hele centen. De niet geleverde delen vallen het eerst weg.
- **6:119**: rente over een deel van een jaar gaat naar het aantal dagen van dat verzuimjaar. De rentevoeten zelf staan in een algemene maatregel van bestuur en zijn invoer.
- **6:119a lid 2 onder b en c**: staat de ontvangst van de factuur niet vast, dan telt de prestatie, ook als een keuring is bedongen.
- **10:108 en 10:109**: woonden de ouders in Nederland, dan geldt alleen 10:109. Naar de letter past ook 10:108 lid 1 onder b, maar dan zou erkenning in Nederland afhangen van erkenning in Nederland.

## Boek 7, titel 5: pacht (art. 7:311 tot en met 7:345)

De titel is nog niet af: afdeling 7 tot en met 14 (7:346 tot en met 7:399e, 59 artikelen) heeft nog geen regel.

| Afdeling | Artikelen | Bestand |
|---|---|---|
| 1 en 2 Algemeen en vorm | 7:311–7:317 | `HuurEnPacht.lean` (7:311, 7:312), `PachtAlgemeen.lean` |
| 3 Goedkeuring door de grondkamer | 7:318–7:324 | `PachtGoedkeuring.lean` |
| 4 Duur | 7:325, 7:326 | `PachtDuur.lean` |
| 5 Pachtprijs | 7:327–7:335 (7:334 is vervallen) | `PachtPrijs.lean` |
| 6 Verplichtingen van de verpachter | 7:336–7:345, zonder 7:338 | `PachtVerpachter.lean` |

Art. 7:338 bevat geen verplichting en heeft daarom geen regel. De gekozen lezingen, met de twijfelgevallen, staan in de kop van elk bestand.

Wat ontbreekt: de Uitvoeringswet grondkamers (BWBR0021912), de maatregel van bestuur van 7:327 lid 1 en de besluiten van de grondkamers
staan niet in Lean; hun uitkomst is invoer. Bij 7:329 verwijst een `vereist` naar art. 12.3 en 13.9 van de Omgevingswet, want
landinrichting is daar nog niet uitgewerkt.

### Nagekeken

Op 31 december 2026 opnieuw nagekeken, 7:313 tot en met 7:345, elk lid, door twee agents die de regels niet schreven. De eerdere tegenlezing en
steekproef hadden achttien echte fouten in de regels gemist. Hersteld, telkens met een stelling die de fout had gevangen:

- **7:313 lid 3**: werkte niet door in de duur van 7:325 (`art7_325_lid1_landEnSchuur`).
- **7:315**: een vastgelegde oevergrens bindt ook een latere verpachter, want zij geldt "jegens een ieder" (5:30 lid 1).
- **7:317 lid 3**: de rechter legt alleen vast als de vordering van lid 2 slaagt (`art7_317_lid3_nietigNiet`).
- **7:319 lid 1**: strijd met een andere wet dan titel 5 is geen weigeringsgrond (`art7_319_lid6_lid7`, `art7_324_lid1_lid2`); 1° tot en met 3° van onder e
  weigeren alleen als de grondkamer ze als schadelijk aanmerkt (`art7_319_lid1_e_gevallen`).
- **7:319 lid 3 en 5**: aanverwanten ontbraken (`art7_319_lid3_naasten`), en de verklaring van burgemeester en wethouders.
- **7:322 lid 1**: het gevolg trad in voordat de twee maanden om waren (`art7_322_lid1_gevolgen`), en de verschoven ingang gold ook na een tijdige
  inzending (`art7_322_325_koppel`).
- **7:323**: na goedkeuring zijn partijen volledig gebonden, niet "niet gebonden" (`art7_323_lid1_terugtreden`).
- **7:324 lid 3**: een inzending op de dag van de goedkeuring telt (`art7_324_lid3_tweeMaanden`).
- **7:326 lid 4 en 7:335**: een wijziging op grond van 6:258 is bij gewone pacht helemaal uitgesloten (`art7_335_geen258`).
- **7:327 lid 3 en 7:333 lid 2**: een besluit of verzoek van vóór de inwerkingtreding telde al.
- **7:330 lid 2**: een prijsdaling hield de vermindering wegens hagel tegen (`art7_330_lid2_perOorzaak`).
- **7:333 lid 3**: de drie jaar ontbraken (`art7_333_lid3_326_lid1_koppel`).
- **7:337 lid 3**: een losse stoornis door een derde hief een ander gebrek op, en een bewering buiten 7:344 telde als gebrek (`art7_344_337_koppel`).
- **7:344 lid 1 en 3**: bij uitwinning en bij de hoofdverpachter gold een eis te veel (`art7_344_vrijwaring`, `art7_344_als_211`).
- **7:345 lid 3**: de rechter kon ook machtigen als de verpachter nooit hoeft op te bouwen, en een verzekering tegen alleen brand was genoeg (`art7_345_wederopbouw`).

De herstelde regels zijn daarna nog eens gelezen door een derde agent. Die vond vier fouten in het herstel, ook hersteld: de machtiging van 7:345 lid 3 vroeg
dat de schuur al weg was, 7:319 lid 6 gold niet voor strijd met titel 5, en twee keer ging het om de duur in 7:325.

Breekproef op de vijf bestanden na het herstel: 298 van 298 veranderingen gevangen.

Niet gemodelleerd: de uitsluitingen van 7:395 tot en met 7:397 voor bepaalde pacht van los land; zij horen bij afdeling 12, die nog geen regel heeft.

## Boek 7, titel 7, afdeling 1 en 2: opdracht en lastgeving

Toestand 9 december 2026 van BWBR0005290. De bestanden staan in `Boek7/`: `Opdracht.lean` (7:400 lid 2 tot en met 7:413) en `Lastgeving.lean` (7:414 tot en met 7:424). De omschrijving van de opdracht, 7:400 lid 1, staat in `Overeenkomsten.lean` en is hergebruikt. Bedragen zijn in centen.

| Artikel | Regel |
|---|---|
| 7:400 lid 2 | `Opzijzetting.bepalingGeldt`, per bepaling, met `Opdrachtbepaling.afwijkenMag` uit 7:413 |
| 7:401 | `art7_401_zorg` (invoer) |
| 7:402 lid 1 en 2 | `Opdrachtaanwijzing.bindend`, `art7_402_lid2_opzegWegensAanwijzing` |
| 7:403 lid 1 en 2 | `art7_403_lid1_informeren`, `art7_403_lid2_verantwoording` |
| 7:404 | `art7_404_zelfVerrichten`, `art7_404_aansprakelijk` (Boek 6, 6:76) |
| 7:405 lid 1 en 2 | `art7_405_lid1_loonVerschuldigd`, `art7_405_lid2_loon` |
| 7:406 lid 1 en 2 | `art7_406_lid1_onkosten`, `art7_406_lid2_gevaar` |
| 7:407 lid 1 en 2 | `art7_407_lid1_verdeling` (Boek 6, 6:6), `art7_407_lid2_geheel` (Boek 6, 6:75–6:77) |
| 7:408 lid 1 en 2 | `Opzegging.toegestaan` |
| 7:408 lid 3 | `Opzegging.geenSchadevergoeding` |
| 7:409 lid 1 en 2 | `art7_409_lid1_eindigtDoorDood`, `Nazorgplichtige.moet` |
| 7:410 lid 1 en 2 | `art7_410_lid1_eindigtVanaf`, `art7_410_lid2_plicht` |
| 7:411 lid 1 en 2 | `art7_411_lid1_recht`, `art7_411_lid2_volleLoon`, `art7_411_loon` |
| 7:412 | `art7_412_termijn`, `art7_412_verjaard` (Boek 3, 3:310b en 3:310d) |
| 7:413 lid 1, 2 en 3 | `art7_413_lid1_geenAfwijking`, `art7_413_lid2_afwijking` (`halfdwingend`), `art7_413_lid3_verjaring` |
| 7:414 lid 1 | `art7_414_lid1_lastgeving` |
| 7:414 lid 2 | geen eigen regel: de keuze van partijen tussen eigen naam en naam van de lastgever. Art. 7:416 geldt in beide gevallen. |
| 7:415 | `art7_415_zelfstandig` (sluit aan op 3:65) |
| 7:416 lid 1 en 2 | `art7_416_lid1_2_wederpartij` (sluit aan op 3:68) |
| 7:416 lid 3 en 4 | `art7_416_lid3_toestemming`, `art7_416_lid4_loon` |
| 7:417 lid 1 en 2 | `art7_417_lid1_tweeLastgevers`, `art7_417_lid2_toestemming` |
| 7:417 lid 3 en 4 | `art7_417_inStrijd`, `art7_417_lid3_loon`, `art7_417_lid4_geenLoon`, en de dwingende varianten `_dwingend` |
| 7:418 lid 1 en 2 | `art7_418_lid1_meldplicht`, `art7_418_lid2_geenLoon`, `art7_418_lid2_dwingend` |
| 7:419 | `art7_419_schade` |
| 7:420 lid 1, 2 en 3 | `art7_420_overgang` (`Overnemingsgrond`, `Overnemingsrecht`), `art7_420_lid3_naam` |
| 7:421 lid 1 en 2 | `art7_421_lid1_derde`, `art7_421_lid2_naam` |
| 7:422 lid 1 | `Lastgevingseinde.eindigt` (sluit aan op 7:408, 3:72 en 3:74), `Lastgevingseinde.vanaf` |
| 7:422 lid 2 | `Lastgevingsbeding.geldigheid`, `Lastgevingsbeding.werking` (sluit aan op 3:74 via `Onherroepelijkheid`) |
| 7:422 lid 3 en 4 | `art7_422_lid3_plicht` (als 7:410 lid 2, alleen na dood of ondercuratelestelling van de lastgever), `art7_422_lid4_plicht` (als 7:409 lid 2) |
| 7:423 lid 1 | `art7_423_lid1_werktTegenDerde` |
| 7:423 lid 2 | `art7_423_lid2_magBedingen`, `Collectiefeinde.eindigt`, `art7_423_lid2_bevoegde` (sluit aan op 4:13 via `art4_13_vanToepassing`) |
| 7:424 lid 1 en 2 | `art7_424_lid1_analoog`, `art7_424_lid2_geenVervoer` |

Alle artikelen met een norm hebben een regel per lid, behalve 7:414 lid 2: dat is een keuze van partijen die geen eigen norm heeft.

### Om te hergebruiken bij opdracht en lastgeving

- `Opzegging.toegestaan` en `Opzegging.geenSchadevergoeding` voor opzeggen van een opdracht of lastgeving; `art7_407_lid1_verdeling` en `art7_407_lid2_geheel` voor meerdere opdrachtgevers of opdrachtnemers.
- `art7_412_verjaard` voor de verjaring van stukken; `art7_413_lid2_afwijking` voor de bescherming van de consument bij een afwijking (`halfdwingend`).
- `art7_416_lid3_toestemming` voor een lasthebber die als wederpartij optreedt; `Lastgevingseinde.eindigt` voor het einde van een lastgeving; `Nazorgplichtige.moet` voor wie na een overlijden moet waarnemen.

### Open normen en wat niet is gemodelleerd

- Invoer, zoals de tekst vraagt: "goede zorg" (7:401), "verantwoord" en "redelijke grond" (7:402), "onverwijld" en "op de hoogte houden" (7:403), het gebruikelijke en het redelijke loon (7:405 lid 2), de hoogte van het redelijke deel (7:411 lid 1), "gewichtige redenen" (7:408 lid 2), "bijzonder gevaar" (7:406 lid 2), "zo nauwkeurig vaststaat" (7:416 tot en met 7:418), "wat de omstandigheden eisen" (7:410 lid 2, 7:422 lid 3 en 4), en de rechtspersoon met statutaire belangen (7:423 lid 2).
- Een gedeeltelijk overgaan (7:420 lid 1, 7:421 lid 1: "voor zover") is per recht een `Bool`. Een bedrag dat maar voor een deel overgaat, is niet gemodelleerd.
- 7:422 lid 1 zegt alleen op welke dag de lastgeving eindigt; een opzegtermijn staat er niet in.

### Gekozen lezingen in opdracht en lastgeving

- **7:408 lid 2**: een opdrachtnemer die niet in een beroep of bedrijf handelt, is niet beperkt. Andere lezing: de beperking geldt voor elke opdrachtnemer.
- **7:409 lid 2**: de tekst eist kennis alleen van de erfgenamen. Voor "degenen in wier dienst of met wie" hij een beroep uitoefende (zijn werkgever en vakgenoten) staat er "een overeenkomstige verplichting" zonder die eis. Andere lezing: ook zij moeten het weten.
- **7:411 lid 2**: de besparingen gaan alleen af van het volle loon, niet van het deel van lid 1. Andere lezing: van beide. De aftrek kan niet onder nul uitkomen (`Nat`).
- **7:413 lid 1**: een beding tegen 7:408 lid 3 is vernietigbaar (3:40 lid 2), omdat die bepaling alleen de opdrachtgever beschermt die niet in beroep handelt. Andere lezing: nietig, omdat lid 1 zonder "ten nadele van" elke afwijking verbiedt.
- **7:413 lid 3**: "op dezelfde voet" is: wat partijen volgens titel 11 van Boek 3 kunnen doen. Afstand vooraf kan dus niet (3:322 lid 3, `art7_413_lid3_afstandVooraf`). Andere lezing: alleen de wet kan afwijken.
- **7:408 lid 3**: "een opzegging" is ook die van de opdrachtnemer. Andere lezing: alleen de opzegging door de consument zelf.
- **7:422 lid 1 onder b**: partijen mogen afspreken dat de lastgeving na de dood van de lasthebber doorloopt, omdat lid 2 alleen onder a dwingend maakt.
- **7:422 lid 2**: een beding zonder het vereiste belang is nietig (3:40 lid 2), ook tussen bedrijven. Andere lezing: bij een consument vernietigbaar, zoals 7:413 lid 2.
- **7:610 lid 1 en 7:400 lid 1** (in `Overeenkomsten.lean`): een arbeidsovereenkomst voor onbepaalde tijd is er een "gedurende zekere tijd". De wet noemt haar zelf zo: "een voor onbepaalde tijd aangegane arbeidsovereenkomst" (7:667 lid 6). Het type `Werkduur` kent daarom geen duur, bepaalde tijd en onbepaalde tijd, en alleen zonder duur ontbreekt de zekere tijd. Een vast contract is dus geen opdracht (`art7_610_onbepaaldeTijd`); werk in dienst zonder loon wel (`art7_400_in_dienst_zonder_loon`). Andere lezing: "zekere tijd" is een bepaalde tijd, en dan zou werk in dienst zonder einddatum een opdracht zijn; dat past niet bij 7:667 lid 6. Rechtspraak en literatuur hierover zijn niet nagegaan.
- **7:416 lid 4**: de regel geeft `true` ook als de lasthebber niet als wederpartij optreedt. Dan zegt lid 4 niets, en het loon van 7:405 blijft.
- **7:417 lid 4**: "een der lastgevers" is consument; dat hoeft niet de koper of huurder te zijn, jegens wie het loon vervalt.
- **7:416 lid 1 en 3:68**: art. 3:68 laat zelfwederpartij "tenzij anders is bepaald". Voor de lastgeving geldt 7:416 lid 1 zonder die uitzondering: `art7_416_lid1_als_3_68` bewijst dat het gelijk is aan 3:68 zonder anders bepaald. Andere lezing: 3:68 geldt, en partijen kunnen het anders regelen.
- **7:422 lid 1**: "behalve door opzegging" betekent "naast opzegging". Bij dood en curatele van de lastgever eindigt de lastgeving pas als de lasthebber het weet; bij faillissement en schuldsanering telt de dag van het feit.
- **7:423 lid 1**: "noch behoorden te kennen" betekent: de uitsluiting werkt tegen een derde die haar kende of had moeten kennen. Een derde te goeder trouw is beschermd.
- **7:423 lid 2, slot**: de verdeling van de nalatenschap is de regel van art. 4:13 lid 1 (`art4_13_vanToepassing`). Verdeeld naar die regel, dan gaat de bevoegdheid van de erfgenamen naar de partner.
- **7:412**: de termijn begint de dag na het einde van de bemoeiingen en duurt vijf jaar; de laatste dag is dezelfde datum vijf jaar later (`Verjaringstermijn` met `dagZelfTeltMee := false`, de gewone telling van Boek 3).

### Nagekeken

Op 31 december 2026 opnieuw nagekeken, 7:400 tot en met 7:424, elk lid, door een agent die de regels niet schreef. De eerste tegenlezing had veertien
echte fouten gemist. Hersteld, met een stelling die de fout had gevangen:

- **7:400 lid 1 en 7:610**: werk voor onbepaalde tijd leek een opdracht (`art7_610_onbepaaldeTijd`).
- **7:400 lid 2**: één afwijkende afspraak zette de hele afdeling opzij, ook wat 7:413 beschermt (`art7_400_lid2_bronnen`).
- **7:406 lid 1**: alleen alles of niets, in plaats van "voor zover" (`art7_406_lid1_voorbeeld`).
- **7:408 lid 3**: alleen bij een opzegging door de consument zelf (`art7_408_lid3_consument`).
- **7:409 lid 2 en 7:422 lid 4**: de plicht lag bij "de mensen in zijn dienst" in plaats van bij zijn werkgever en vakgenoten (`art7_409_lid2_plicht`).
- **7:411**: het redelijke deel kon hoger zijn dan het loon (`art7_411_bedrag`).
- **7:417 lid 4**: ook zonder dubbele lasthebber verviel het loon (`art7_417_lid4_makelaar`).
- **7:420 en 7:421**: "in eigen naam", "voor overgang vatbaar" en, bij lid 2, de onderlinge verhouding ontbraken (`art7_420_overgang_grenzen`, `art7_421_derde`).
- **7:422 lid 1**: een lastgeving eindigde niet door opzegging (`art7_422_gronden`).
- **7:422 lid 2**: het beding dat de lastgever niet kan opzeggen, het afwijkingsverbod en het vertrouwen van de wederpartij (3:74 lid 2) ontbraken (`art7_422_lid2_belang`, `art7_422_lid2_vertrouwen`).
- **7:423 lid 1 en 2**: de uitsluiting gold ook na het einde, en het beding was er voor iedereen (`art7_423_lid1_uitsluiting`, `art7_423_lid2_opzeggen`).

### Ontbrekende regelingen en niet nagegaan

- De Faillissementswet bestaat in de repository, maar art. 7:420 tot en met 7:422 noemen er geen artikel van. Faillissement en de schuldsaneringsregeling zijn hier feiten (invoer).
- Rechtspraak over opdracht en lastgeving is niet geraadpleegd.

### Breekproef op afdeling 1 en 2

Op 31 december 2026, na het herstel, met `tools/breek.py --alles`: `Overeenkomsten.lean` 38 van 38, `Opdracht.lean` 58 van 58 en `Lastgeving.lean` 78 van 78 veranderingen gevangen.

## Boek 10: internationaal privaatrecht

Bron: BWBR0030068, toestand 1 juli 2026 (opgehaald op 30 december 2026). Titel 1 tot en met 16; vervallen artikelen (10:29, 10:39–10:41, 10:43, 10:44, 10:46, 10:48–10:50, 10:52, 10:67–10:69, 10:71–10:78, 10:80, 10:82–10:84, 10:146) tellen niet mee. Mappen: `Boek10/`.

### Titel 1: algemene bepalingen

Alle zeventien geldende artikelen (10:1 t/m 10:17) hebben een regel per lid, in `Boek10/Algemeen.lean`. Geen artikel staat open. De titel levert de begrippen voor de rest van het boek: `Staat` (het recht van een staat is zijn naam), `Rechtskeuze`, `Nationaliteiten`, `PersoonlijkRecht`, `BijzonderDwingend` en `Vormfeiten`, en de regels voor openbare orde en voorrang.

| Artikel | Regel |
|---|---|
| 10:1 | `art10_1_voorrang` |
| 10:2 | `art10_2_ambtshalve` |
| 10:3 | `art10_3_procesrecht` |
| 10:4 | `art10_4_voorvraag` |
| 10:5 | `art10_5_toepassing` |
| 10:6 | `art10_6_openbareOrde` |
| 10:7 lid 1, 2, 3 | `BijzonderDwingend`, `art10_7_lid2_verwezenAchterwege`, `art10_7_lid3_vreemdGevolg` |
| 10:8 lid 1, 2 | `art10_8_lid1_ontsnapt`, `art10_8_lid2_ontsnapt` |
| 10:9 | `art10_9_gevolg` |
| 10:10 | `Rechtskeuze.vormGoed` |
| 10:11 lid 1, 2 | `Nationaliteiten.nationaalRecht`, `art10_11_lid2_beroep` |
| 10:12 lid 1, 2, 3 | `art10_12_lid1`, `art10_12_lid2`, `art10_12_lid3_staten` |
| 10:13 | `art10_13_bewijs` |
| 10:14 | `art10_14_verjaring` |
| 10:15 lid 1, 2, 3 | `art10_15_stelsel` |
| 10:16 lid 1, 2 | `art10_16_nationaalRecht`, `PersoonlijkRecht.eerbiedigd` |
| 10:17 lid 1, 2 | `art10_17_lid1`, `PersoonlijkRecht.eerbiedigd` |

Zonder regel: geen. Alle zeventien artikelen bevatten een norm.

**Verdragen en verordeningen**

- **Rome I** (Verordening (EG) nr. 593/2008), nieuw: `Europa/VerordeningRomeI`. Bron: PB L 177 van 4.7.2008, blz. 6, Nederlandse tekst via publications.europa.eu, opgehaald op 31 december 2026. EUR-Lex gaf geen tekst. Art. 13 staat in `bron/artikelen.txt`. **Vereist: ja**, bij 10:11 lid 2 (`art10_11_lid2_beroep`).
- **Vreemdelingenwet 2000** (bestaand, geen verdrag). Art. 28 en 45c worden gebruikt via `Vreemdelingenwet2000/H03`: `Verblijf`, `Vergunningsoort` en `asielvergunning`. Geen `vereist`, want die staan in Lean. Art. 33 is vervallen; de verwijzing staat in `Verwijzingen.lean` (bedoeld onbekend).
- Art. 10:1 noemt geen bepaald verdrag, alleen "voor Nederland bindende internationale en communautaire regelingen". Geen `vereist`.

**Gekozen lezingen**

- **10:2**: een verzoek van een partij verandert de aanwijzing niet. Een rechtskeuze loopt via 10:10, niet via een verzoek (`art10_2_verzoekVerandertNiets`).
- **10:4**: de voorvraag is alleen zelfstandig als de andere vraag aan vreemd recht is onderworpen. Volgt die Nederlands recht, dan geeft het artikel geen eigen aanknoping (`none`); welk recht dan geldt, zegt het artikel niet (`art10_4_nederlands`).
- **10:6**: de wet zegt niet welk recht geldt als het vreemde recht wegvalt. De regel zet `none`.
- **10:7 lid 2**: "voor zover" is hier voor de hele zaak: het verwezen recht blijft achterwege.
- **10:11 lid 1**: bij meer nationaliteiten zonder verblijf in één van die staten telt de nauwste band. Is die niet ingevuld, dan is het resultaat `none`.
- **10:11 lid 2**: de reikwijdte (meerzijdig, buiten Rome I, een natuurlijke persoon) is invoer en staat in de regel; buiten die reikwijdte geeft zij `none`. De uitkomst van art. 13 Rome I is invoer (`toegelaten`); de regel rekent er niet mee, en de voorwaarden staan in die verordening. De `vereist` blijft: Rome I heeft in Lean geen regels om mee te koppelen, en de nabouw is verwijderd (ADR 0005). Zodra Rome I er is, moet de koppel een stelling zijn die beide noemt, en de invoer eruit.
- **10:12 lid 2**: de staat van verricht telt niet mee; alleen de staten van de personen en van hun gewone verblijf. Lid 2 geldt alleen als de personen in verschillende staten zijn; dat volgt uit `partijStaten` (`art10_12_lid2_zelfdeStaat`). Lid 2 voegt zo iets toe aan lid 1 (`art10_12_lid2_verruimt`).
- **10:13**: de vermoedens en de bewijslastregels volgen het recht van de rechtsverhouding. Voor de rest van het bewijs zegt art. 10:13 niets (`none`). Dat het dan het procesrecht van art. 10:3 volgt, is een lezing: de tekst zegt het niet.
- **10:15**: de regels van de staat zelf gaan voor. De nauwste band is het vangnet van lid 3, als die regels niets aanwijzen.
- **10:17 lid 1**: woonplaats en verblijfplaats zijn hier staten, en invoer. De woonplaats van art. 1:10 BW telt niet. De oude vergunning van art. 33 telt mee als `asielOnbepaald`, omdat de tekst haar nog noemt.

**Invoer (open normen en besluiten die niet in Lean staan)**: "kennelijk onverenigbaar" (10:6), "zo veel belang" en "aard en strekking" (10:7), "kennelijk ... zeer geringe mate" en "veel nauwere band" (10:8), "onaanvaardbare schending" (10:9), "voldoende duidelijk" (10:10), "toegelaten volgens art. 13 Rome I" en de reikwijdte van lid 2 (10:11 lid 2), een vermoeden of bewijslastregel van het beheerste recht (10:13), de vormvereisten van vreemd recht (10:12), en de staten van woonplaats en verblijf (10:17).

**Breekproef** (31-12-2026, `breek.sh Boek10/Algemeen.lean --alles`): 31 veranderingen, 31 gevangen, 0 gemist. Eerdere ronde: 29 veranderingen, 22 gevangen, 7 gemist (`&&` en `||` in `BijzonderDwingend.geldt`, `Rechtskeuze.vormGoed` en `art10_8_lid1_ontsnapt`, `!=` naar `==` in 10:7 lid 3, `any` naar `all` in 10:12 lid 2, en twee vergunningsoorten in `art10_17_beschermd`); daarop zijn negen stellingen toegevoegd. `breek.py` verandert geen `=` en geen `if`: de vangst van 10:4 en 10:13 is daarom met de oude regel apart nagegaan, en de stellingen `art10_4_nederlands` en `art10_13_zonderVermoeden` vangen die.

**Nagekeken** op 31 december 2026, door een tegenlezer die de regels niet schreef: alle 17 geldende artikelen (10:1 t/m 10:17), elk lid naast de officiële tekst. Fouten: 3, hersteld. 10:4: de voorwaarde op de hoofdvraag ontbrak (`art10_4_nederlands`). 10:12 lid 2: de voorwaarde "in verschillende staten" ontbrak (`art10_12_lid2_zelfdeStaat`). 10:13: de regel gold voor het hele bewijs, niet alleen voor vermoedens en bewijslast (`art10_13_zonderVermoeden`). Bij het 10:11-punt: 0 tekstfouten en één lacune. De nabouw van art. 13 Rome I klopte met de tekst, maar is op grond van ADR 0005 weggehaald. De reikwijdte van lid 2 (meerzijdig, buiten Rome I, een natuurlijke persoon) ontbrak; die staat nu in de regel, met stellingen (`art10_11_lid2_buitenMeerzijdig`, `art10_11_lid2_nietNatuurlijk`, `art10_11_lid2_volgtRomeI`). Totaal: 3 fouten (10:4, 10:12 lid 2, 10:13) en 0 bij 10:11, plus één lacune bij 10:11.

**Nog open**: `vereist VerordeningRomeI art "13"` bij 10:11 lid 2, tot Rome I in Lean staat.
## Boek 7, titel 7, afdeling 3 en 4: bemiddeling en agentuur

Toestand 9 december 2026 van BWBR0005290. De bestanden staan in `Boek7/`: `Bemiddeling.lean` (7:425 tot en met 7:427) en `Agentuur.lean` (7:428 tot en met 7:445). De opdracht, 7:400 lid 1, staat in `Overeenkomsten.lean` en is hergebruikt, evenals 7:610 lid 1 en de regels 7:417 en 7:418 uit `Lastgeving.lean`. Het einde door overlijden (7:438 lid 2) gebruikt de wettelijke verdeling van Boek 4 (`art4_13_vanToepassing`); de verjaring (7:444) gebruikt de termijn van Boek 3. Bedragen zijn in centen; data zijn dagnummers.

| Artikel | Regel |
|---|---|
| 7:425 | `art7_425_bemiddeling` (is een opdracht: `art7_425_is_opdracht`) |
| 7:426 lid 1 en 2 | `art7_426_loon` (`Uitvoering426`) |
| 7:427 | `art7_427_tweeKanten`, `art7_427_417_inStrijd` (met 7:417 lid 1 tot en met 3), `art7_427_417lid4_geenLoon` (met 7:417 lid 4), `art7_427_418_geenLoon` (met 7:418 lid 1 en 2) |
| 7:428 lid 1 | `art7_428_lid1_agentuur` (7:425 zonder ondergeschiktheid, voor bepaalde of onbepaalde tijd; `art7_428_lid1_is_425_met_duur`) |
| 7:428 lid 2 | `art7_428_lid2_afdelingGeldt`; `vereist` Wet op het financieel toezicht |
| 7:428 lid 3 | `art7_428_lid3_geschrift` |
| 7:429 lid 1 | `art7_429_lid1_aansprakelijk` |
| 7:429 lid 2 | `art7_429_lid2_omvang` (`Delcredere`) |
| 7:429 lid 3 | `art7_429_lid3_maximum` |
| 7:429 lid 4 | `art7_429_lid4_matiging` |
| 7:430 lid 1 | `art7_430_lid1_medewerking` |
| 7:430 lid 2 | `art7_430_lid2_documentatie` |
| 7:430 lid 3 | `art7_430_lid3_waarschuwing` |
| 7:430 lid 4 | `art7_430_lid4_mededeling` |
| 7:431 lid 1 | `Provisiegrond.vervuld`, `art7_431_lid1_recht` |
| 7:431 lid 2 | `art7_431_lid2_naEinde` |
| 7:431 lid 3 | `art7_431_lid3_recht` |
| 7:432 lid 1 | `art7_432_lid1_geachtAanvaard`, `art7_432_lid1_uiterlijk` |
| 7:432 lid 2 | `art7_432_lid2_uitdrukkelijk` |
| 7:432 lid 3 | `art7_432_lid3_uiterlijk` |
| 7:433 lid 1 | `art7_433_lid1_periodeGeldig`, `art7_433_lid1_uiterlijk`, `art7_433_lid1_tijdig`, `art7_433_lid1_opgave` |
| 7:433 lid 2 | `Stukkenverzoek.toewijsbaar`, `art7_433_lid2_deskundige` |
| 7:433 lid 3 | `art7_433_lid3_inzageAan` |
| 7:433 lid 4 | `art7_433_lid4_geheimhouding` |
| 7:434 | `art7_434_opeisbaar` |
| 7:435 lid 1 | `art7_435_lid1_beloning` |
| 7:435 lid 2 | `art7_435_lid2_factoren` (geen formule in de tekst) |
| 7:436 | `art7_436_onbepaald` |
| 7:437 lid 1 | `art7_437_lid1_bevoegd`, `art7_437_lid1_termijnMaanden` |
| 7:437 lid 2 | `art7_437_lid2_minimum`, `art7_437_lid2_toegestaan` |
| 7:437 lid 3 | `art7_437_lid3_eindeKalendermaand` |
| 7:438 lid 1 | `art7_438_lid1_eindigt` |
| 7:438 lid 2 | `art7_438_lid2_tijdig`, `art7_438_lid2_opzegtermijn`, `art7_438_lid2_bevoegden` |
| 7:439 lid 1 | `art7_439_lid1_schadeplichtig` |
| 7:439 lid 2 | `art7_439_lid2_dringend` |
| 7:439 lid 3 | `art7_439_lid3_wederpartijSchadeplichtig` |
| 7:439 lid 4 | `art7_439_lid4_beding` |
| 7:440 lid 1 | `art7_440_lid1_verzoek` |
| 7:440 lid 2 | `art7_440_lid2_schadeplicht` |
| 7:440 lid 3 | `art7_440_lid3_toegestaan` |
| 7:440 lid 4 | `art7_440_lid4_aanvang` |
| 7:440 lid 5 | `art7_440_lid5_eindtijdstip` |
| 7:441 lid 1 | `art7_441_lid1_som` |
| 7:441 lid 2 | `art7_441_lid2_verminderen` |
| 7:441 lid 3 | `art7_441_vergoeding` |
| 7:442 lid 1 | `art7_442_lid1_recht` |
| 7:442 lid 2 | `art7_442_lid2_maximum` |
| 7:442 lid 3 | `art7_442_lid3_tijdig` |
| 7:442 lid 4 | `Agentuureinde.geenVergoeding` |
| 7:443 lid 1 | `art7_443_lid1_geldig` |
| 7:443 lid 2 | `art7_443_lid2_geldtOp` |
| 7:443 lid 3 | `Bedingeinde.geenRechten` |
| 7:443 lid 4 | `art7_443_lid4_tenietDoen` |
| 7:444 | `art7_444_verjaard` |
| 7:445 lid 1 | `art7_445_lid1` (`AgentuurAbsoluut`) |
| 7:445 lid 2 | `art7_445_lid2` (`AgentuurHalf`) |

Alle leden hebben een regel. Elke regel komt in een stelling voor, of gebruikt een andere regel.

### Samenhang in Lean

- 7:425 is een opdracht (7:400 lid 1). Een agent in dienst tegen loon, voor bepaalde of onbepaalde tijd, is geen agent (7:610 lid 1, `art7_428_voorbeelden`). Een agentuur zonder ondergeschiktheid is een bemiddelingsovereenkomst van 7:425 (`art7_428_lid1_is_425_met_duur`).
- 7:427 past 7:417 lid 1 tot en met 4 en 7:418 toe op de tussenpersoon (`art7_427_voorbeelden`, `art7_427_417_lid4`).
- 7:436 maakt de overeenkomst onbepaald; 7:437 lid 1 geeft dan de opzegbevoegdheid. Zonder afspraak is de termijn van 7:437 lid 1 bij een looptijd van nul jaar vier maanden, en dat is ook wat 7:438 lid 2 zelf noemt (`art7_438_voorbeelden`).
- 7:438 lid 2 gebruikt de wettelijke verdeling van 4:13.
- 7:440 lid 1 onder a gebruikt de dringende reden van 7:439 lid 2. 7:441 lid 1 rekent met de schadeplicht van 7:439 lid 1 en 7:440 lid 2 (`art7_441_voorbeelden`).
- 7:442 lid 4 onder a gebruikt 7:439 lid 3 met de rollen omgekeerd. 7:443 lid 3 gebruikt 7:439 lid 1 (onder a) en lid 3 (onder b) en 7:440 lid 2 (onder c) (`art7_443_lid3_onverwijld`).
- 7:445 lid 1 noemt 7:401 tot en met 7:403 en 7:426 lid 2, maar die regels worden hier niet gebruikt (zie hieronder).

### Open normen en wat niet is gemodelleerd

- Invoer, zoals de tekst vraagt: "kennelijke wanverhouding" (7:429 lid 4) en het deel dat de rechter laat staan; "redelijke termijn" (7:430 lid 4, 7:431 lid 2); "nodig in de omstandigheden" (7:430 lid 1 en 2); "aanzienlijk geringere mate" en "redelijkerwijs niet voor zijn rekening" (7:430 lid 3, 7:435 lid 1); "dringende reden" (7:439 lid 2); "billijk" en "verandering in de omstandigheden" (7:431 lid 3, 7:440 lid 1 onder b, 7:442 lid 1 onder b); "onbillijk benadeeld" (7:443 lid 4); "aanzienlijke voordelen" en "aanmerkelijk" (7:442 lid 1 onder a); het bedrag van de beloning, de som en de vergoeding (7:441, 7:442 lid 2); "bemiddeling" (7:428 lid 1), die uit de prestatie niet blijkt.
- Niet gemodelleerd: de inhoud van een schriftelijke afspraak die van het delcredere-beding afwijkt (7:429 lid 2; `Delcredere.schriftelijkAnders` is alleen een vlag). De Wft zelf: 7:428 lid 2 maakt de hele afdeling niet van toepassing, maar de andere regels hangen niet af van `afdelingGeldt`.
- Niet gemodelleerd: "voor zover" in 7:442 lid 1 en 7:443 lid 1 maakt van elk onderdeel een Bool; een deel van een bedrag of van een gebied is niet vastgelegd.
- 7:435 lid 2 zegt dat de verdiende provisie en alle andere factoren meetellen, zonder formule; de regel legt alleen vast dat ze meetellen.
- "Alle andere factoren" (7:435 lid 2) en "de verdiende provisie en andere factoren" (7:441 lid 1): de tekst geeft geen formule, dus de beloning en de som zijn invoer. Reden: het gewicht van die factoren is een oordeel.
- 7:444 zonder stuiting van de verjaring (Boek 3).
- 7:445 lid 1 noemt 7:401 tot en met 7:403 en 7:426 lid 2 als dwingend. Die bepalingen gelden dus ook voor de agentuur; hier is alleen het verbod vastgelegd.
- 7:429 lid 4, tweede zin (waar de rechter op let) en 7:436 ("op dezelfde voorwaarden") staan alleen in de toelichting.
- De agentuur is een bemiddelingsovereenkomst van 7:425 zonder ondergeschiktheid en met een duur (`art7_428_lid1_is_425_met_duur`). De wet past 7:426 zelf op de handelsagent toe (7:432 lid 1, 7:445 lid 1).
- Rechtspraak, literatuur en de parlementaire geschiedenis van de agentuur (handelsagent) zijn niet geraadpleegd.

### Gekozen lezingen

- **7:425, tegen loon**: elke tegenprestatie die geen `geen` is, ook loon in natura (zoals 7:610). Andere lezing: alleen in geld.
- **7:427**: een tussenpersoon die voor de wederpartij werkt of zelf als wederpartij optreedt (`art7_427_tweeKanten`), is in 7:417 lid 1 een dubbele lasthebber, en 7:418 geldt dan niet naast 7:417 (`alGeregeldIn416Of417`). Voor 7:417 lid 2 geldt de opdrachtgever als consument; voor lid 4 volstaat dat de opdrachtgever of de wederpartij consument is; het loon vervalt jegens de koper of huurder. Andere lezing: 7:418 geldt ook daarnaast. De tweede zin leest als uitbreiding: de regel geldt met of zonder loon.
- **7:428 lid 1, zonder ondergeschikt te zijn**: niet "in dienst" in de zin van 7:610. Andere lezing: ondergeschiktheid als feit (gezag in de praktijk). De agentuur zonder ondergeschiktheid is een bemiddelingsovereenkomst van 7:425 (`art7_428_lid1_is_425_met_duur`); andere lezing: een eigen overeenkomst naast 7:425, zonder die koppeling.
- **7:426 lid 2**: "hem" in "niet aan hem kan worden toegerekend" is de opdrachtgever.
- **7:432 lid 1, termijn**: de in de overeenkomst bepaalde uiterste dag (invoer); anders één maand na de mededeling van de order. De redelijke termijn van 7:430 lid 4 is hier niet dezelfde invoer als de termijn in de overeenkomst.
- **7:433 lid 1**: voor de twee- en driemaandelijkse opgave geldt dezelfde deadline: het einde van de maand na het einde van de periode. Andere lezing: de deadline loopt anders, maar de tekst zegt dat niet.
- **7:433 lid 4**: de handelsagent is altijd gebonden. De deskundige en de derde zijn niet gebonden tegenover de handelsagent voor een gegeven uit lid 1. Andere lezing: ook zij zijn gebonden.
- **7:442 lid 2**: het gemiddelde per jaar is de beloning over de laatste vijf jaar (of de hele, kortere duur) gedeeld door de duur in maanden, maal twaalf.
- **7:437 lid 1, vermeerderingen**: vier maanden, na drie jaar vijf en na zes jaar zes; elke vermeerdering hoort bij de vier maanden. Andere lezing: zij tellen op, dus na zes jaar zeven.
- **7:437 lid 2, eerste zin**: "jaar" is het jaar van de overeenkomst waarin de opzegging wordt gedaan (1 is het eerste jaar). Andere lezing: het jaar waarin de opzeggingstermijn loopt.
- **7:438 lid 2, negen maanden**: een opzegging op de dag die negen maanden na het overlijden valt, telt nog mee (`≤ maandenLater`). Andere lezing: die dag telt niet mee.
- **7:440 lid 4**: de week van indiening telt als week 0; "de vierde week volgende op" is week 4. Andere lezing: 28 dagen na indiening.
- **7:442 lid 3**: een mededeling op de dag één jaar na het einde telt nog mee (`≤ jarenLater`). Andere lezing: strikt vóór die dag.
- **7:443 lid 3 onder b**: de dringende reden moet onverwijld aan de principaal zijn gemeld, en de principaal moet een verwijt treffen. De onverwijld-eis is een eigen voorwaarde, naast het verwijt van 7:439 lid 3. Andere lezing: de onverwijld-eis zit al in 7:439 lid 3, en de losse voorwaarde is dan overbodig. De gevolgen staan in `art7_443_lid3_onverwijld`.
- **7:444**: de dag van het feit telt niet mee, zoals `Verjaringstermijn` van Boek 3 (7:412).
- **7:445 lid 1**: een afwijking is nietig (3:40 lid 2): het verbod geldt voor beide partijen. Andere lezing: vernietigbaar waar het artikel alleen de agent beschermt.
- **7:445 lid 2**: een afwijking ten nadele van de handelsagent is vernietigbaar (art. 3:40 lid 2, `halfdwingend`).

### Breekproef

Op 31 december 2026, na het herstel, met `tools/breek.py --alles`: `Bemiddeling.lean` 12 van 12 en `Agentuur.lean` 157 van 159 veranderingen gevangen. De twee gemiste veranderen geen uitkomst: de tak zonder werk in 7:428 lid 1
(7:425 geeft daar al `false`) en `<` tegenover `≤` in 7:429 lid 4 (bij gelijke provisie en bedrag is het resultaat gelijk).

### Nagekeken

Steekproef van de coördinator, 31 december 2026: vijf getrokken artikelen uit 7:400–7:445 en titel 9 (7:403, 7:414, 7:427, 7:602, 7:608), twee fouten,
beide bij 7:427 en hersteld met een stelling: een tussenpersoon die zelf als wederpartij optreedt ontbrak, en 7:417 lid 4 eiste dat de koper of huurder zelf
de consument is.

Op 31 december 2026 opnieuw nagekeken, 7:425 tot en met 7:445, elk lid, door een agent die de regels niet schreef. Eerdere lezingen hadden dertien echte
fouten gemist. Hersteld, met een stelling die de fout had gevangen:

- **7:426**: lid 1 en lid 2 spraken elkaar tegen als het loon van de uitvoering afhing (`art7_426_voorbeelden`).
- **7:428 lid 1**: "voor een bepaalde of een onbepaalde tijd" ontbrak (`art7_428_lid1_is_425_met_duur`).
- **7:430 lid 2 en 4**: twee plichten zaten in één vlag (`art7_430_voorbeelden`).
- **7:431 lid 3**: een nieuwe agent zonder voorganger kreeg niets als zijn recht uit lid 1 kwam (`art7_431_lid3_opvolger`).
- **7:432 lid 1**: een order gold al als aanvaard terwijl de termijn nog liep (`art7_432_lid1_termijnLoopt`).
- **7:433 lid 3**: ook een mondelinge afspraak telde (`art7_433_voorbeelden`).
- **7:437 lid 1**: na zes jaar zeven maanden in plaats van zes (`art7_437_voorbeelden`).
- **7:437 lid 2**: een kortere termijn voor de principaal kon toch (`art7_437_voorbeelden`).
- **7:441 lid 3**: volledige schadevergoeding kwam niet in de plaats van de som (`art7_441_voorbeelden`).
- **7:442 lid 4 onder b**: elke ziekte was genoeg, ook als de agent gewoon verder kon (`art7_442_voorbeelden`).
- **7:443 lid 1 en 2**: een klantenkring zonder gebied was genoeg, en een beding van drie jaar gold helemaal niet (`art7_443_lid2_twee_jaar`).
- **7:445 lid 2**: ook een afwijking ten gunste van de agent was vernietigbaar (`art7_445_voorbeelden`).

Verworpen als bevinding: 7:432 lid 1 verwijst niet verkeerd naar 7:426. De agentuur is een bemiddelingsovereenkomst en 7:445 lid 1 noemt 7:426 zelf.

### Titel 2: de naam

Alle negen geldende artikelen (10:18 t/m 10:26) staan in `Boek10/Naam.lean`. Art. 10:18 heeft geen norm: het zegt alleen dat de titel mede uitvoering geeft aan het Verdrag van München (zie hieronder). Het telt daarom niet mee, en staat hier met die reden. De overige acht hebben een regel per lid. Geen artikel staat open, behalve de twee `vereist`-punten hieronder.

| Artikel | Regel |
|---|---|
| 10:18 | geen regel: geen norm, alleen de uitvoering van het Verdrag van München |
| 10:19 lid 1 | `art10_19_lid1`, `art10_19_lid1_omstandigheden`, `art10_19_renvoi` |
| 10:19 lid 2 | `art10_19_lid2`, `Nationaliteiten.vreemdMeer`, `art10_19_renvoi` |
| 10:20 | `art10_20_naamrecht` |
| 10:21 | `art10_21_vermelding` |
| 10:22 lid 1 | `art10_22_lid1` |
| 10:22 lid 2 | `art10_22_lid2_wijzigt` |
| 10:23 lid 1 | `art10_23_lid1_toegepast`, `art10_23_lid1_mededeling` |
| 10:23 lid 2 | `art10_23_lid2_verbeterbaar` |
| 10:24 lid 1 | `art10_24_lid1_erkend` |
| 10:24 lid 2 | `art10_24_lid2_naam` |
| 10:25 lid 1 onder a, b, c, d, e, f | `art10_25_lid1_a` t/m `art10_25_lid1_f`, met `Keuzemaker` (wie verklaart) |
| 10:25 lid 2 | `art10_25_lid2_ambtenaar` |
| 10:25 lid 3 | `art10_25_lid3_vreemdeNaam`, en `art10_25_naamMag` voor de naam per onderdeel |
| 10:26 | `art10_26_wijzigt`, `art10_26_naam` |

Lid 1 onder g van 10:25 (de andere nationaliteit is onverschillig) heeft geen eigen regel: de functies onder a t/m f nemen die nationaliteit niet als invoer, en dat is de stelling zelf.

**Verdragen en verordeningen**

- **Verdrag van München** (5 september 1980, Trb. 1981, 72), genoemd in 10:18 als dat waaraan de titel uitvoering geeft. Nieuw: nee, niet gekoppeld. Er is geen map (geen `Internationaal/`-map voor dit verdrag), de tekst staat niet in de officiële XML, en het BWBV-nummer kon niet worden opgehaald (geen netwerk tijdens het werk). Geen `vereist`: 10:18 heeft geen norm, en 10:19 rekent met de regel uit de wet, niet met een artikel van het verdrag. Wie de tekst ophaalt, kan een map `Internationaal/VerdragMunchen` maken en 10:19 lid 1 koppelen.
- **Rijkswet op het Nederlanderschap** (BWBR0003738, bestaand): art. 12 lid 2 gekoppeld aan `art10_22_lid2_wijzigt` via `art12_lid2_naamswijziging`. Art. 6 lid 6: `vereist RijkswetNederlanderschap art "6" lid 6` bij 10:22 lid 2, **open**; de bepaling staat nog niet in Lean.
- **Wet op de rechtsbijstand** (BWBR0006368, bestaand, zonder regels in Lean): `vereist WetOpDeRechtsbijstand` bij 10:23 lid 2 voor "van rechtswege kosteloos", **open**. Het artikelnummer is niet vastgesteld: de XML van die wet is niet in de cache.
- **Boek 1** (bestaand, gekoppeld): 1:5 lid 2, 3 en 4 (`Naamgeval.keuzeToegestaan`, voor 10:25); 1:24 lid 1 (`Registerfout.onvolledigOfMisslag.rechtbankNodig`, voor 10:23 lid 2); 1:233 (`art1_233_minderjarig`, voor 10:25 onder b).
- **Titel 1** (gekoppeld): 10:5 (renvoi, stelling `art10_19_renvoiAnders`), 10:10 (`Rechtskeuze.geldig`, voor 10:19 lid 2), 10:11 lid 1 (`Nationaliteiten.nationaalRecht`, voor 10:19 lid 2 en 10:22).
- Rome I, of een andere EU-verordening: niet genoemd in 10:18 tot 10:26, dus niet gebruikt.

**Gekozen lezingen**

- **10:19 lid 1**: een vreemdeling is wie de Nederlandse nationaliteit niet heeft. Een Nederlander met een andere nationaliteit valt onder 10:20 en niet onder lid 2 (`art10_19_lid2_nederlander`).
- **10:19 lid 1, zin over het IPR**: het naamrecht volgt de terugverwijzing van het IPR van de staat, in één stap (`art10_19_renvoi`). Dat wijkt af van 10:5, en de stelling `art10_19_renvoiAnders` laat dat zien. Een keten van terugverwijzingen wordt niet verder gevolgd; de tekst zegt niets over een tweede stap. Dezelfde zin geldt voor lid 2 en 10:22 lid 1: de titel spreekt overal van "recht".
- **10:19 lid 1, zin over de omstandigheden**: de omstandigheden worden alleen voor de naam naar het naamrecht beoordeeld; voor elke andere vraag blijft het eigen recht (`art10_19_lid1_omstandigheden`).
- **10:19 lid 2**: de rechtskeuze voor een nationaliteit van de persoon is toegelaten door lid 2 zelf; alleen de vorm van 10:10 telt (`Rechtskeuze.geldig`). Een keuze voor een staat die geen nationaliteit van hem is, telt niet.
- **10:20, tweede zin**: het familierecht telt niet; het Nederlandse recht blijft het naamrecht van een Nederlander.
- **10:21**: een latere vermelding kan alleen als er meer dan één nationaliteit is, en niet voor het toegepaste recht.
- **10:22 lid 1**: verlies van een nationaliteit zonder nieuwe valt niet onder lid 1 (`none` laat `voor` gelden). De tekst spreekt van "de nieuwe nationaliteit". De terugverwijzing van het IPR volgt uit de lezing van "recht" in 10:19 lid 1, tweede zin; 10:22 zegt dat niet.
- **10:22 lid 2**: de naam verandert door de keuze onder 10:25 onder b (feit), art. 6 lid 6 van de Rijkswet (invoer, open), of art. 12 lid 2 van de Rijkswet (Lean).
- **10:23 lid 2**: de akte die is opgemaakt zonder de inhoud van het andere recht, is een misslag. De verbetering gaat daarom via de rechtbank (1:24 lid 1), zoals `art10_23_lid2_rechtbank` laat zien. `opgemaakt` is niet vrij: het is `!inhoudBekend`, met dezelfde invoer als lid 1. Bij bekende inhoud is de akte op deze grond niet verbeterbaar (`art10_23_lid2_bekendNietVerbeterbaar`).
- **10:24 lid 1**: de enige uitsluiting is een onverenigbaarheid met de openbare orde die ook op iets anders berust dan dat een ander recht is toegepast (`andereGrond`). Alleen het andere recht is geen grond om te weigeren (`art10_24_lid1_enkeleGrond`).
- **10:24 lid 2**: een naamskeuze van 10:25 gaat voor de erkende naam (`art10_24_lid2_keuzeGaatVoor`).
- **10:25 onder b**: de tekst noemt geen lid van 1:5 voor de naam; de namen zijn die van de geboorte met twee ouders (`geboorteTweeOuders`). Er is geen termijn van twee jaar; is het kind bij de optie zestien, dan verklaart het zelf, in plaats van de ouders (`art10_25_lid1_b_ouders`). Of het kind bij de erkenning minderjarig was, volgt uit 1:233. Een meerderjarigverklaring vóór de erkenning (1:253ha; invoer `meerderjarigVerklaard`) maakt dat het niet was: dan valt het niet onder b (`art10_25_lid1_b_meerderjarigVerklaard`).
- **10:25 onder a, c en f**: het kind dat zestien was, verklaart binnen dezelfde termijn van twee jaar als de ouders. De tekst zegt daar dat het "kan" verklaren; wij laten de keuze van de ouders ernaast bestaan. Andere lezing: ook hier alleen het kind.
- **10:25 onder e**: het kind zelf kan niet verklaren (`art10_25_lid1_e_geenKind`).
- **10:25 onder c**: de namen zijn die van lid 3 zin 2 (`adoptieOverig`). Zin 1 en zin 4 geven dezelfde namen (`art10_25_lid1_c_zinnen`); zin 3 (één adoptant) past niet bij "hun beider" in c. Dat is een lezing: de tekst zegt niet uitdrukkelijk dat c twee adoptanten veronderstelt.
- **10:25 onder d**: het bezit van het Nederlanderschap per ouder is invoer; dat ten minste één van hen het bezit, is de regel (`art10_25_lid1_d_eenVolstaat`).
- **10:25 lid 1 onder g**: de andere nationaliteit telt voor a tot en met f niet mee; zij telt alleen mee via lid 3 (`art10_25_lid1_g_lid1Naam`, `art10_25_lid1_g_onverschillig`).
- **10:25 lid 3**: een nationaliteit die het kind na registratie krijgt, wordt door de aanroeper in de nationaliteiten opgenomen (lezing).
- **10:26**: "vóór 1 januari 1990 in de registers opgenomen" is de datum van opneming in de akte.

**Invoer (open normen en besluiten die niet in Lean staan)**: de terugverwijzing van het IPR van andere staten (10:19 lid 1 en 2, `terug`); de rechtskeuze van partijen (10:19 lid 2); of de inhoud van het andere recht kan worden vastgesteld (10:23 lid 1); of de verzoeker belanghebbende is en of het OM vordert (10:23 lid 2); de onverenigbaarheid met de openbare orde en de andere grond (10:24 lid 1); of de naam alleen uit het andere recht volgt (10:25 lid 3); het stuk van de autoriteit van de nationaliteit (10:26); de feiten over erkenning, adoptie, optie en ouderschap (10:25), of het kind vóór de erkenning meerderjarig is verklaard (10:25 onder b), en per ouder of die het Nederlanderschap bezit (10:25 onder d).

**Nagekeken** op 31 december 2026: een tegenlezer heeft de regels naast de officiële tekst gelegd (BWBR0030068, toestand 1 juli 2026). Getrokken: alle negen artikelen, 10:18 t/m 10:26, 14 leden met een norm (10:18 heeft er geen). Fouten: 2, hersteld door de schrijver. 10:25 lid 1 onder b: de meerderjarigverklaring van 1:253ha ontbrak; een kind dat vóór de erkenning meerderjarig was, viel ten onrechte onder b (`art10_25_lid1_b_meerderjarigVerklaard`). 10:23 lid 2: `opgemaakt` was een vrije Bool; nu afgeleid van `inhoudBekend` (`art10_23_lid2_bekendNietVerbeterbaar`). Daarnaast twee docstrings, hersteld: 10:22 lid 1 (de terugverwijzing volgt uit de lezing van 10:19 lid 1, tweede zin, niet uit 10:22 zelf) en 10:22 lid 2 (`keuzeOptie` omvat ook de naamskeuze van het kind zelf vanaf zestien; `art10_22_lid2_kindKiestOptie`). De docstring van 10:19 lid 1 over de omstandigheden noemde de derde zin "tweede zin"; hersteld (`art10_19_lid1_omstandigheden_naamAnders`). De regel `art10_26_naam` kreeg een stelling (`art10_26_naam_voor1990`), zodat hij in een stelling voorkomt.

Gaten: onder c geldt de koppeling aan zin 2 voor de namen; zin 1 en zin 4 geven dezelfde namen (`art10_25_lid1_c_zinnen`), en de docstring zegt dat nu. Onder g: `art10_25_lid1_g_lid1Naam` en `art10_25_lid1_g_onverschillig`. Onder d: "ten minste een van de ouders" staat nu in Lean; het bezit per ouder is invoer (`art10_25_lid1_d_eenVolstaat`).

**Steekproef van de coördinator**, 31 december 2026: vier getrokken artikelen uit 10:1–10:34 (10:9, 10:23, 10:25, 10:33), één fout, hersteld met een
stelling: bij 10:25 lid 1 onder b mochten de ouders ook nog kiezen als het kind al zestien was.

**Breekproef** (31-12-2026, `breek.sh Boek10/Naam.lean --alles`): eerste ronde 56 veranderingen, 34 gevangen, 22 gemist. De gemiste grenzen (`<=` naar `<`, `2` naar `3`, `16` naar `17`) en de voorwaarden van 10:25 onder a t/m f, 10:22 lid 2, 10:23 lid 1 en 2 en 10:26 zijn daarop met stellingen gevangen (`binnenTweeJaar_grens`, `zestienOp_grens`, `art10_25_lid1_*_voorwaarden`, `art10_25_lid1_*_kind`, `art10_19_lid2_tweeNationaliteiten`, `art10_22_lid2_rwn6Alleen`, `art10_23_lid1_bekendGeenMededeling`, `art10_23_lid2_omAlleen`, `art10_26_stukOfNl`). Een tweede verandering maakte `Rechtskeuze.vormGoed` tot `Rechtskeuze.geldig`, zodat de toelating meetelt; `vormGoed` leest het veld `toegelaten` niet. Tweede ronde: 56 van 56 gevangen, 0 gemist.

**Breekproef na de tegenlezing** (31-12-2026, `python3 -I tools/breek.py Wetgeving/Rijk/BurgerlijkWetboek/Boek10/Naam.lean --alles`): 58 veranderingen, 58 gevangen, 0 gemist. De fout in 10:25 onder b (de meerderjarigverklaring) is ook met de hand gecontroleerd: in een kopie die die verklaring negeert, falen `art10_25_lid1_b_voorwaarden`, `art10_25_lid1_b_meerderjarigVerklaard` en `art10_25_lid1_b_kind`. `breek.py` verandert geen `=` en geen `if`; die blijven onbeproefd. De stellingen `art10_23_lid2_bekendNietVerbeterbaar` en `art10_22_lid2_kindKiestOptie` zijn niet met de hand gemuteerd.

**Nog open**: `vereist RijkswetNederlanderschap` (art. 6 lid 6) bij 10:22 lid 2, en `vereist WetOpDeRechtsbijstand` bij 10:23 lid 2 (zonder artikel). Het Verdrag van München is niet gekoppeld (zie hierboven).
## Boek 7, titel 9: bewaarneming (art. 7:600 tot en met 7:609)

Toestand 9 december 2026 van BWBR0005290. Het bestand is `Boek7/Bewaarneming.lean`. Het bereik bevat geen letterartikelen. Het steunt op `Overeenkomsten.lean` (`Contract`, `Prestatie`, `Tegenprestatie`, `art7_610_arbeidsovereenkomst`), op Boek 3 (`Object`, `art3_2a_zaakbepalingenGelden`, `Goed.registergoed`, `Retentie` uit titel 10) en op Boek 6 (`Oorzaak`, `Tekortkoming.schadeplichtig`, `art6_6_verdeling`, `art6_162_lid1_schadevergoeding`). Bedragen zijn in centen, tijd in dagen.

| Artikel | Regel |
|---|---|
| 7:600 | `art7_600_bewaarneming` (met 7:400 lid 1, 3:2a lid 2 en 7:610) |
| 7:601 lid 1 | `art7_601_lid1_loon` (het beroep); `art7_601_loonVerschuldigd` (met `bewaarloonBedongen`, een lezing buiten 7:601 en 7:617) |
| 7:601 lid 2 | `art7_601_lid2_hoogte` |
| 7:601 lid 3 | `art7_601_lid3_vergoeding` |
| 7:602 | `art7_602_oorzaak` (zorg als invoer; schuld in de zin van 6:75) |
| 7:603 lid 1 | `art7_603_lid1_gebruik` |
| 7:603 lid 2 | `art7_603_lid2_onderbewaring` |
| 7:603 lid 3 | `art7_603_lid3_staatIn` (met `art7_601_loonVerschuldigd`), `art7_603_lid3_oorzaak` (6:76) |
| 7:604 | `art7_604_afdracht` |
| 7:605 lid 1 | `art7_605_lid1_dag` (teruggave en terugneming) |
| 7:605 lid 2 | `art7_605_lid2_tijdstip` |
| 7:605 lid 3 | `art7_605_lid3_plaats` |
| 7:605 lid 4 | `art7_605_lid4_nagekomen` (`Tekortkoming.nagekomen`; zie `art7_605_lid4_openstaand`) |
| 7:606 | `art7_606_teruggave` (6:6 lid 2), `art7_606_schade` (6:6 lid 2 en 6:75) |
| 7:607 lid 1 | `art7_607_lid1_leveringZaken` |
| 7:607 lid 2 | `art7_607_lid2_registergoed` |
| 7:608 lid 1 | `art7_608_lid1_onderbewaarnemerTegenBewaargever` (met `art7_608_grens`) |
| 7:608 lid 2 | `art7_608_lid2_derde` |
| 7:608 lid 3 | `art7_608_lid3_onderbewaarnemer` |
| 7:608 lid 4 | `art7_608_lid4_inroepbaar` |
| 7:609 lid 1 en 2 | `art7_609_lid1_zaak`, `art7_609_lid2_uitgesloten`, `art7_609_aansprakelijk` |
| 7:609 lid 3 | `art7_609_lid3_retentie` (een `Retentie`, als wettelijk geval) |

Elk lid met een norm heeft een regel.

### Open normen en invoer

- 7:601 lid 2: het redelijke loon (`redelijk`). Het gebruikelijke loon is een feit (`gebruikelijk`, `Option`).
- 7:601 lid 1: het beroep of bedrijf waarin de overeenkomst is aangegaan.
- 7:602: of de zorg van een goed bewaarder is genomen.
- 7:603 lid 1: "nodig om de zaak in goede staat te houden of te brengen" (`nodigVoorBehoud`) en de toestemming. Lid 2: "in het belang van de bewaargever noodzakelijk". Lid 3: de omstandigheden die niet aan de bewaarnemer zijn toe te rekenen, en of de onderbewaarnemer goed oppaste.
- 7:606: per bewaarnemer de oorzaak van het tekortschieten.
- 7:604: de vruchten met dag en bedrag.
- 7:605 lid 2: "gewichtige redenen", het verzoek, de gerechtelijke bewaring en het tijdstip van de kantonrechter. Lid 4: of de zaak in de ontvangen staat is teruggegeven.
- 7:608: de vordering buiten overeenkomst (art. 6:162 met de gedraging, de schuld, de toerekening en de schade), en of de bewaarnemer of onderbewaarnemer wist of had moeten weten dat zijn wederpartij tegenover de eiser niet bevoegd was (lid 4).
- 7:609: de gast met intrek, de meegebrachte zaken, de beschadiging of het verlies, de gedragingen van wie de gast meebracht of uitnodigde, de schade door de zaken van de gast, en de openstaande posten.

### Wat niet is gemodelleerd

- 7:600: "toevertrouwt of zal toevertrouwen" is niet gemodelleerd. Het object is de zaak die bewaard wordt; of die al is overgedragen, staat er niet.
- 7:603 lid 3: hoeveel de aansprakelijkheid is, is niet gemodelleerd.
- 7:605 lid 1: de teruggave-dag is niet gekoppeld aan verzuim (6:82). De regel rekent met de vordering als tijdstip, zonder ingebrekestelling.
- 7:610 lid 2: wanneer 7:600 tot en met 7:609 botsen met de arbeidsovereenkomst van titel 10, en die dan voorgaat, wordt niet beslist. Deze regels gelden naast 7:610.
- De bevoegde rechter (de kantonrechter van het arrondissement waar de zaak is) en de procedure. "Gerechtelijke bewaring" in 7:605 lid 2 is invoer; de tekst geeft geen artikelnummer, en `WetboekVanBurgerlijkeRechtsvordering` is niet nagegaan.
- Gedeeltelijke bedragen, "voor zover": 7:601 lid 3 rekent met een getal, 7:603 lid 1 met een Bool. Een deel dat over de grens valt, is niet uitgewerkt.
- 7:607: een ceel of ander stuk aan toonder of order is een Bool, geen eigen soort.
- 7:608: de aansprakelijkheid als wederpartij is alleen ja of nee (`Tekortkoming.schadeplichtig`), niet het bedrag.
- 7:609 lid 1: "als een bewaarnemer aansprakelijk" is de schadeplicht van de hotelhouder uit de tekortkoming die de aanroeper meegeeft.
- 3:291 (werking tegen derden) en 3:292 (verdeling van de opbrengst) van het retentierecht zijn niet gekoppeld.

### Gekozen lezingen

- **7:600 en dieren**: een dier is een zaak in de zin van 7:600 via 3:2a lid 2. Andere lezing: alleen zaken in de zin van 3:2. De stelling `art7_600_dier` laat het verschil zien.
- **7:600 en 7:610 lid 2**: bewaren in dienst tegen loon voor zekere tijd voldoet aan beide omschrijvingen. Volgens 7:610 lid 2 gelden de bepalingen naast elkaar, en bij strijd gaat 7:610 voor. Deze regel blijft dus gelden; de strijd zelf is niet beslist. Andere lezing: de in-dienst-bewaring is alleen een arbeidsovereenkomst en valt dan buiten 7:600.
- **7:601 lid 1 en bewaarloon** (`bewaarloonBedongen`): lid 1 noemt alleen het beroep. Dat bedongen loon, de tegenprestatie die niet `geen` is, is een eigen lezing: geen van de teksten zegt het uitdrukkelijk. 7:617 lid 1 geldt niet hier; dat artikel regelt alleen de vorm van loon in de arbeidsovereenkomst van titel 10. De lezing is gekozen omdat 7:603 lid 3 de bewaring "niet tegen bewaarloon" onderscheidt van de bewaring tegen vergoeding, en een tegenprestatie in natura is ook een vergoeding. Andere lezing: alleen geld is bewaarloon (`bewaarloonGeldLezing`). De twee lezingen verschillen alleen bij `.anders` (`art7_601_lezingen_verschil_alleen_anders`); `art7_603_lid3_lezingGeld` laat zien wat dat voor 7:603 lid 3 betekent.
- **7:601 lid 2**: het gebruikelijke loon gaat voor het redelijke loon, en is geen gebruikelijk loon, dan geldt het redelijke. Andere lezing: de rechter bepaalt beide.
- **7:602**: het niet in acht nemen van de zorg is schuld in de zin van 6:75 (`art7_602_oorzaak`). Andere lezing: schuld is een afzonderlijk oordeel over verwijtbaarheid, en het niet nemen van de zorg is daarvan één feit.
- **7:603 lid 3**: de uitzondering geldt alleen voor een gratis bewaring waarin de bewaarnemer door niet-toerekenbare omstandigheden moest onderbewaren. Lezing: "genoodzaakt" en "door niet toe te rekenen omstandigheden" zijn één voorwaarde (één vlag), want de tekst koppelt ze met "ten gevolge van".
- **7:604**: de dag van ontvangst en de dag van teruggave tellen mee. Andere lezing: de dag van teruggave telt niet mee, want de zaak is dan al weg.
- **7:605 lid 1 en 2**: noemt de overeenkomst een later tijdstip, dan geldt dat, want lid 2 gaat van zo'n tijdstip uit. Andere lezing: lid 1 geeft altijd recht op onverwijlde teruggave.
- **7:605 lid 2**: het tijdstip van de kantonrechter gaat voor de overeenkomst, alleen met gewichtige redenen, op verzoek, en niet in gerechtelijke bewaring. De stelling `art7_605_lid2_grenzen` toont de voorwaarden.
- **7:605 lid 4**: elke afwijkende staat bij teruggave is niet nagekomen. Andere lezing: een verbetering met gebruik dat 7:603 lid 1 toestaat, valt daar buiten. De tekst van lid 4 zegt dat niet.
- **7:606**: de teruggave van één zaak is ondeelbaar (6:6 lid 2), dus hoofdelijk ook zonder tekortkoming (`art7_606_teruggave`). De "tenzij" van 7:606 geldt daarom alleen voor de schadevergoeding (`art7_606_schade`), met per bewaarnemer de oorzaak bij hem. Zonder toerekening is er geen schadeplicht. Andere lezing: de "tenzij" geldt ook voor de teruggave.
- **7:608 lid 1 tot en met 3**: de grens is de schadeplicht van de bewaarnemer als wederpartij (`schadeplichtig`, 6:74). Lid 3 neemt dezelfde tekortkoming als lid 2 voor de onderbewaarnemer. Andere lezing: de onderbewaarnemer heeft een eigen overeenkomst met de bewaarnemer.
- **7:608 lid 4**: "wist of had behoren te weten" is een feit. Is dat waar, dan vervalt de grens, en de vordering buiten overeenkomst geldt onverkort (`art7_608_niet_inroepbaar`).
- **7:609 lid 1**: de hotelhouder is als bewaarnemer aansprakelijk als zijn tekortkoming schadeplichtig is (6:74). Andere lezing: de aansprakelijkheid volgt rechtstreeks uit de bewaring, zonder tekortkoming.
- **7:609 lid 3**: het retentierecht is een wettelijk geval (3:290) voor de zaken van lid 1, en het openstaande bedrag is de som van de vier posten, met daarnaast de zorgkosten van 3:293.

### Verwijzingen en ontbrekende regelingen

- Gebruikt Boek 6 (6:162, 6:6, 6:74, 6:75, 6:76) en Boek 3 (3:2a, 3:10, 3:290, 3:293). Alles staat al in Lean; er is geen `vereist`.
- Geen verwijzing naar een regeling die ontbreekt. Rv (gerechtelijke bewaring) niet gezocht.

### Breekproef

Op 31 december 2026, na het herstel, met `breek.sh --alles`: 41 van 45 veranderingen gevangen. De vier gemiste veranderen geen uitkomst: twee zijn waarden van een voorbeeld
waar de regel niet naar kijkt, en twee zijn `bijRechtsopvolging` in 7:606, waarbij beide takken hetzelfde geven.

### Nagekeken

Op 31 december 2026 nagekeken, 7:600 tot en met 7:609, elk lid, door een agent die de regels niet schreef. Vijf echte fouten, hersteld met een stelling:

- **7:603 lid 3**: de bewaarnemer was ook aansprakelijk als de onderbewaarnemer niets fout deed (`art7_603_lid3_alsEigen`).
- **7:605 lid 1**: een afgesproken dag van vóór de vordering haalde de teruggave naar voren, en de terugneming ontbrak (`art7_605_lid1_onverwijld`).
- **7:606**: bij overmacht betaalde ieder van de bewaarnemers een gelijk deel, in plaats van niets (`art7_606_overmacht`).
- **7:609 lid 2**: de uitzondering stond los van de regel (`art7_609_aansprakelijkheid`).
- **7:609 lid 3**: het retentierecht gold niet voor zorgkosten (3:293; `art7_609_lid3_retentie_voorbeelden`).

### Titel 3, afdeling 1: voltrekking en erkenning van het huwelijk

De artikelen 10:27 t/m 10:34 staan in `Boek10/HuwelijkVoltrekking.lean`. Art. 10:29 is vervallen en telt niet mee. Art. 10:34a hoort bij afdeling 2 en is hier niet uitgewerkt. Geen geldend artikel staat open.

| Artikel | Regel |
|---|---|
| 10:27 | `art10_27_vanToepassing` (met `Huwelijkskwestie`) |
| 10:28 | `art10_28_voltrekbaar`, met `Huwelijksvoornemen.magTrouwen` uit Boek 1 |
| 10:29 | vervallen, geen regel |
| 10:30 | `art10_30_toegelaten` (met `Voltrekker`) |
| 10:31 lid 1 | `art10_31_lid1` |
| 10:31 lid 2 | `art10_31_lid2` |
| 10:31 lid 3 | `art10_31_lid3_recht`, met `art10_19_renvoi` uit titel 2 |
| 10:31 lid 4 | `art10_31_lid4` |
| 10:32 | `art10_32_onthouden`, met `Erkenningsfeiten.onderA` t/m `onderE` (onder a t/m e) |
| 10:33 | `art10_33_erkend` |
| 10:34 lid 1 | `art10_34_lid1_vanToepassing` |
| 10:34 lid 2 | `art10_34_lid2_periode`, `art10_34_lid2_geldig` (met `Partijnationaliteit` en `art10_6_openbareOrde` uit titel 1) |
| 10:34 lid 3 | `art10_34_lid3_periode` |

**Verdragen en verordeningen**

- **Haags Huwelijksverdrag 1978** (Verdrag inzake de voltrekking en de erkenning van de geldigheid van huwelijken, 's-Gravenhage 14 maart 1978, Trb. 1987, 137; BWBV0002012). Nieuw: `Internationaal/HuwelijksVerdrag1978`, met de artikelnummers 1 t/m 31 in `bron/artikelen.txt`. Bron: de XML van het Basiswettenbestand, toestand 1 mei 1991 (verdragenbank 000878). **Vereist: ja**, bij: 10:27 (art. 1 en 7), 10:28 (art. 3), 10:30 (art. 2), 10:31 lid 1 en 2 (art. 9), 10:31 lid 4 (art. 10), 10:32 (art. 11 en 14), 10:33 (art. 12), 10:34 lid 1 (art. 15) en 10:34 lid 2 (art. 9).
- Boek 1 (`HuwelijkVereisten`) en titel 1 en 2 (`Algemeen` en `Naam`) bestaan en staan in Lean: die worden gebruikt, geen `vereist`.
- Vreemd recht en de regelingen van andere staten: invoer, want die staan niet in Lean.

**Gekozen lezingen**

- **10:27**: of een keuze van recht nodig is, volgt uit de nationaliteit en de woonplaats. De tekst geeft geen formule; dat oordeel is invoer (`keuzeVanRecht`). De uitsluitingen van art. 8 van het Verdrag (militaire huwelijken, scheeps- en luchtvaarthuwelijken, huwelijken bij volmacht, postume en vormloze huwelijken) staan niet in de BW-tekst en zijn hier niet verwerkt.
- **10:28**: "indien" is een voorwaarde die volstaat. Lezing: de tekst zegt niet dat alleen het Nederlandse recht een huwelijk kan voltrekken (art. 3 onder 2 van het Verdrag laat ook het recht van de verwijzingsregels toe). Een beletsel uit Boek 1 maakt het onmogelijk (`art10_28_beletselTelt`). "Ieder der echtgenoten" is hier het hele voornemen, want de verwantschap van art. 1:41 raakt beiden.
- **10:30**: de ambtenaar moet het Nederlandse recht in acht nemen; een diplomaat of consul volgt de voorschriften van het recht van zijn staat, zolang geen partij de Nederlandse nationaliteit heeft. Alleen voor voltrekking in Nederland.
- **10:31 lid 3**: het recht van een staat omvat zijn IPR, één stap ver, zoals 10:19 lid 1, en dat geldt voor lid 1 (`art10_31_renvoiTelt`) en lid 2 (`art10_31_lid2_renvoiTelt`). Andere lezing: alleen het materiële recht van die staat telt; dan wordt niet teruggewezen.
- **10:31 lid 4**: een vermoeden is weerlegbaar, ook al staat dat niet in de tekst. Art. 10 van het Verdrag zegt het uitdrukkelijk.
- **10:32 onder a**: de Nederlandse band van het partnerschap geldt niet voor het eerdere huwelijk. De uitzondering voor een ontbonden band geldt per band: een ontbonden huwelijk heft het partnerschap met een Nederlandse band niet op (`art10_32_huwelijkOpgeheven_partnerschapBlijft`), en een ontbonden partnerschap het huwelijk niet (`art10_32_partnerschapOpgeheven_huwelijkBlijft`). Andere lezing: de band geldt ook voor het huwelijk. Het partnerschap met een Nederlandse band staat niet in art. 11 van het Verdrag (zie BEVINDINGEN.md).
- **10:32 onder d en e**: uitdrukkelijke instemming met de erkenning maakt de grond ongedaan. Onder d ook de bekwaamheid nu, beide samen.
- **10:33**: de uitzondering van art. 12, tweede zin, van het Verdrag (andere vraag onder recht van een niet-verdragsluitende staat) staat niet in de BW. De BW past altijd toe.
- **10:34 lid 1 en 2**: "na 1 januari 1990" is strikt: lid 2 begint de dag erna (`art10_34_lid2_dagZelfNiet`). De dag zelf valt onder lid 1, dat geldt voor huwelijken vanaf die dag (`art10_34_lid1_lid2`). "Onverminderd artikel 6" is `art10_6_openbareOrde`: de openbare orde gaat voor.
- **10:34 lid 2, de partijen**: de nationaliteiten worden per partij gecontroleerd. Welke partij de Nederlandse nationaliteit heeft en welke die van de staat, maakt niet uit. Heeft één partij beide en de andere geen van beide, dan geldt lid 2 niet (`art10_34_lid2_beideBijEen`).
- **10:34 lid 3**: art. 10:30 geldt na 15 januari 1999, en alleen voor de buitenlandse diplomatieke of consulaire ambtenaar; voor de ambtenaar van de burgerlijke stand verandert lid 3 niets (`art10_34_lid3_ambtenaarBuiten`). Op 15 januari 1999 zelf geldt geen van de leden; zie BEVINDINGEN.md (`art10_34_gat15Januari1999`). Dat is een gat in de tekst; het is niet gerepareerd.

**Invoer (open normen en feiten die niet in Lean staan)**: "kennelijk onverenigbaar" (10:32, en via 10:6 in 10:34 lid 2), de keuze van recht (10:27), de nationaliteiten van de partijen en de Nederlandse band (10:30, 10:32, 10:34), de rechtsgeldigheid naar het recht van een staat (10:31 lid 1), "toegestaan" en "voldoet aan het recht van de vertegenwoordigde staat" (10:31 lid 2), en "overeenkomstig het recht van de vertegenwoordigde staat" (10:34 lid 2), de huwelijksverklaring en het weerleggen van het vermoeden (10:31 lid 4) en de bekwaamheid en vrije toestemming (10:32 onder d en e).

**Nagekeken** op 31 december 2026: een tegenlezer heeft de regels naast de officiële tekst gelegd (BWBR0030068, toestand 1 juli 2026). Getrokken: 10:27 t/m 10:34, 17 normen (de leden en onderdelen, met de aanhef van 10:32). Fouten: 6, alle hersteld door de schrijver, elk met een stelling die de fout vangt: 10:30 (het recht van de vertegenwoordigde staat ontbrak, `art10_30_diplomaatZonderVoorschriften`); 10:31 lid 2 (de terugverwijzing van lid 3 gold niet voor lid 2, `art10_31_lid2_renvoiTelt`); 10:32 onder a (één vlag voor beide banden, `art10_32_huwelijkOpgeheven_partnerschapBlijft`); 10:34 lid 2 (1 januari 1990 telde mee, `art10_34_lid2_dagZelfNiet`); 10:34 lid 2 (de nationaliteiten werden niet per partij gecontroleerd, `art10_34_lid2_beideBijEen`); 10:34 lid 3 (de datum gold ook voor de ambtenaar van de burgerlijke stand, `art10_34_lid3_ambtenaarBuiten`).

**Breekproef** (31-12-2026, `breek.sh Boek10/HuwelijkVoltrekking.lean --alles`): eerste ronde 48 veranderingen, 36 gevangen, 12 gemist: de voorwaarden van 10:32 onder b, d en e, de "of" tussen de gronden van 10:32, de voorwaarden van 10:33 en de voorwaarden van 10:34 lid 2. Daarop zijn tien stellingen toegevoegd (`art10_32_onderBVerbroken`, `art10_32_onderDOpgeheven`, `art10_32_onderDZonderInstemming`, `art10_32_alleenB` t/m `alleenE`, `art10_33_nietRechtsgeldig`, `art10_33_onthoudenWint`, `art10_34_lid2_voorwaarden`). Tweede ronde: 48 van 48 gevangen, 0 gemist. `breek.py` verandert geen `match` en geen `=`; de keuze in 10:30 en de renvoi in 10:31 lid 3 zijn daarom niet met de breekproef getest, alleen met de stellingen.

**Breekproef na de tegenlezing** (31-12-2026, `python3 -I tools/breek.py Wetgeving/Rijk/BurgerlijkWetboek/Boek10/HuwelijkVoltrekking.lean --alles`): 54 veranderingen, 54 gevangen, 0 gemist. Na het toevoegen van `art10_31_lid2_nietDiplomatiek` opnieuw 54 van 54; `breek.py` raakt de stellingen dus niet aan, en de nieuwe stelling kwam er niet bij als verandering. Met de hand gemuteerd, buiten de repo, omdat `breek.py` een identifier, een `=` en een `match`-arm niet beproeft: het `diplomatiek` in 10:31 lid 2 (faalt op `art10_31_lid2_nietDiplomatiek`), de voorwaarde over de ambtenaar in 10:34 lid 3 (faalt op `art10_34_lid3_ambtenaarBuiten`) en de ambtenaar-tak van 10:30 (faalt op `art10_30_ambtenaarZonderNlRecht`). Elk van de drie faalt op de genoemde stelling.

**Niet gecontroleerd**: `lake exe wetgeving kwaliteit --bijwerk` en `controleer` heb ik niet gedraaid; `lake build` over het geheel ook niet. Ook niet nagegaan: welke voorbehouden Nederland bij het Verdrag heeft gemaakt (art. 6 en 15), zie de README van `HuwelijksVerdrag1978`.

## Interpretatiekeuzes

- "in de gemeente Nissewaard gevestigd" (5:13 lid 3 c) is gelezen als statutaire zetel (2:27 lid 4 a, 2:286 lid 4 d), niet als feitelijk adres.
