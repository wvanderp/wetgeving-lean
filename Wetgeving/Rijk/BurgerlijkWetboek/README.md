# Burgerlijk Wetboek

BWBR0005288, toestand van 2026-12-09, [brontekst](https://wetten.overheid.nl/BWBR0005288/2026-12-09). Elk boek heeft een eigen nummer en versie; 9 december 2026 is de nieuwste daarvan.

## Uitgewerkt

- Bronnen (BWB-repository, geldend op 25 december 2026): Boek 1 BWBR0002656 (toestand 1-1-2027; voor "ontzetting" ook 1-11-2014), Boek 2 BWBR0003045 (1-7-2026), Boek 3 BWBR0005291 (1-7-2025), Boek 4 BWBR0002761 (1-7-2025), Boek 5 BWBR0005288 (1-1-2024), Boek 6 BWBR0005289 (9-12-2026), Boek 7 BWBR0005290 (9-12-2026), Boek 7A BWBR0006000 (1-7-2025), Boek 10 BWBR0030068 (1-7-2026).
- Zaak, onroerend en roerend (3:2, 3:2a, 3:3) in `Boek3/Zaken.lean`: `art3_2_zaak`, `art3_3_onroerend`, `art3_3_lid2_roerend`.
- `Boek1/CurateleEnGezag.lean`: `staatOnderCuratele` voor 3:7 lid 1 a, `ontzet_letterlijk` en `ontzet_ruim` voor 3:7 lid 1 b. `art3_3_onroerend` en `rechtsgrondVanZeggenschap` voor 3:6 lid 2 j en 3:22 lid 1.
- `Boek1/Naamgebruik.lean` (1:9) en `Boek1/BeedigdeVerklaring.lean` (1:45) voor de [Wet BRP](../WetBasisregistratiePersonen/README.md); `Boek1/Minderjarigheid.lean` (1:233) voor de [Wet tijdelijk huisverbod](../WetTijdelijkHuisverbod/README.md).
- `art3_296_lid1_veroordeling` in `Boek3/Rechtsvorderingen.lean` (veroordeling tot nakoming) en `Boek6/OnrechtmatigeDaad.lean` (6:162) voor de [zaak over consulaire bijstand in Gaza](../../../Rechtspraak/RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md).
- `Boek6/Incassokosten.lean` (6:96 lid 2 onder c en lid 4–8): wanneer een consument of een bedrijf incassokosten moet betalen. De hoogte staat in het [Besluit vergoeding voor buitengerechtelijke incassokosten](../BesluitVergoedingIncassokosten/README.md). Toestand 9-12-2026.
- `Boek6/AlgemeneVoorwaarden.lean` (6:231 onder a, 6:236 aanhef en 6:238 lid 2): bij twijfel geldt de uitleg die voor de consument het gunstigst is. Gebruikt in het [scenario over decemberzegels](../Postwet2009/Scenarios/DecemberzegelsVanVorigJaar.lean). Toestand 9-12-2026.
- Boek 7A is helemaal uitgewerkt, zie [hieronder](#boek-7a-maatschap-bruikleen-altijddurende-rente-spel-en-slotbepalingen).

## Gewijzigd sinds de toestand van 1 januari 2024

De tekst van alle artikelen is met een script vergeleken. Van de artikelen met een regel zijn gewijzigd:

- **1:5 lid 1 en 3** (1 juli 2025): wie alleen adopteert, geeft het kind zijn naam, tenzij hij voor de oude naam of een combinatie kiest.
- **1:16 lid 3**: de ambtenaar van de burgerlijke stand mag ook in dienst zijn van een openbaar lichaam of bedrijfsvoeringsorganisatie.
- **1:17a en 1:17b** (1 januari 2027, Stb. 2026, 149): oude registers gaan naar de decentrale archiefdienst van de [Archiefwet 2026](../Archiefwet2026/README.md), en alleen een archivaris beheert ze. Een bestaande archiefbewaarplaats telt vanzelf als zo'n dienst.
- **1:282a lid 2** (nieuw): de gezamenlijke voogdij eindigt daags na verzending als de beschikking uitvoerbaar bij voorraad is.
- **3:83 lid 3 en 4, 3:94 lid 5, 3:239 lid 5** (1 juli 2025): een verbod op overdracht of verpanding van een handelsvordering is nietig, en de mededeling gebeurt schriftelijk. Voor oude afspraken geldt dat vanaf 1 oktober 2025 ([Overgangswet](../OvergangswetNieuwBurgerlijkWetboek/README.md) 85a).
- **3:288 onder f** (1 juli 2025): een voorrecht voor kinderalimentatie.
- **3:305a lid 2 onder a**: de uitzondering voor een bestuur met niet-uitvoerende bestuurders is geschrapt, omdat 2:44a en 2:291a niet in werking zijn.
- **3:305ca** (nieuw, 8 november 2024): vorderingen voor zakelijke gebruikers van platforms ([Verordening (EU) 2019/1150](../../Europa/VerordeningOnlineTussenhandel/README.md) 14).
- **3:310 lid 2** (1 mei 2024): bij gaswinning uit het Groningenveld begint de termijn van dertig jaar na de laatste bodembeweging.

Alleen de woorden zijn anders in 1:198, 1:227 (het College in plaats van de stichting), 1:230, 1:253g, 1:253o, 1:298, 1:322, 1:342 en 3:305. In Boek 2, 6, 7, 7A en 10 raakt geen wijziging een regel; 6:193c, 7:271 en 7:277 staan alleen in een toelichting, en die klopt nog.

## Openstaand bij 1 januari 2027

De beurt die het BW naar 2027 bracht, brak af voordat de meldingen van de slotlezers waren hersteld. Daarom staat het BW nog in
[ACTUEEL.md](../../../ACTUEEL.md) en is `bron` niet verzet. Nog te herstellen, met de officiële tekst ernaast:

- **7:252b** (`Inkomensdaling.kan`): bij een verhoging uit 2026 kiest de regel de groep met de grenzen van 2027.
- **7:257 lid 2** (`gebrekVoorleggen`): de voorwaarde dat de verhuurder het gebrek niet binnen zes weken heeft verholpen, ontbreekt.
- **7:260 lid 3** (`Servicekostenverzoek.ontvankelijk`): zonder formulier is het verzoek van de verhuurder niet te behandelen, terwijl art. 18 lid 3
  Uitvoeringswet huurprijzen woonruimte de huurcommissie dan een vast bedrag laat vaststellen.
- **Art. V lid 2 Stb. 2025, 156** (`servicekostenverzoekOudRecht`): de regel vraagt niet of het een verzoek als bedoeld in 7:260 is.
- **2:53a lid 1** (`art2_53a_vormToegestaan`): statuten van een vereniging die een vorm verbieden, kan de regel niet uitdrukken.
- **Art. 12.6 lid 2 Archiefwet 2026** (`art12_6_inGebreke`): de twee jaar gelden alleen voor een gemeente die op 1 januari 2027 geen archivaris had.

De lezers noemden daarnaast twijfels over de huurregels, het overgangsrecht van het vergaderrecht en enkele stellingen die minder bewijzen dan
hun naam zegt. Die zijn niet nagelopen.

## Boek 1: personen- en familierecht

Elk geldend artikel van Boek 1 heeft een regel. Toestand 1 januari 2027 van BWBR0002656; 1:253z tot en met 1:253zd staan in die tekst, maar treden niet in werking (ingetrokken door Stb. 2014, 105). Alle bestanden staan in `Boek1/`.

| Titel | Artikelen | Bestand |
|---|---|---|
| 1 Algemene bepalingen | 1:1–1:3 | `Verwantschap.lean` |
| 2 Naam | 1:4–1:9 | `Naam.lean`, `Naamgebruik.lean` |
| 3 Woonplaats | 1:10–1:15 | `Woonplaats.lean` |
| 4 Burgerlijke stand | 1:16–1:29f | `BurgerlijkeStand.lean`, `GeboorteEnOverlijden.lean`, `Vondeling.lean`, `LatereVermeldingen.lean` |
| 5 Huwelijk | 1:30–1:80 | `HuwelijkVereisten.lean`, `BeedigdeVerklaring.lean`, `HuwelijkVoltrekking.lean`, `Nietigverklaring.lean` |
| 5A Geregistreerd partnerschap | 1:80a–1:80g | `GeregistreerdPartnerschap.lean` |
| 6 Rechten en plichten van echtgenoten | 1:81–1:92a | `RechtenEchtgenoten.lean` |
| 7 Gemeenschap van goederen | 1:93–1:113 | `Gemeenschap.lean` |
| 8 Huwelijkse voorwaarden | 1:114–1:143 | `HuwelijkseVoorwaarden.lean` |
| 9 en 10 Ontbinding, scheiding van tafel en bed | 1:149–1:183 | `Echtscheiding.lean` |
| 11 Afstamming | 1:197–1:212 | `Afstamming.lean`, `Levensonderhoud.lean` (1:208) |
| 12 Adoptie | 1:227–1:232 | `Adoptie.lean`, `Adoptiegevolgen.lean` (1:229 lid 4 en 5) |
| 13 Minderjarigheid | 1:233–1:244 | `Minderjarigheid.lean`, `Minderjarigen.lean`, `GezagKoppelingen.lean` (1:235 lid 4) |
| 14 Gezag | 1:245–1:377 | `OuderlijkGezag.lean`, `GezagKoppelingen.lean` (met naam, omgang en levensonderhoud), `CurateleEnGezag.lean` (1:245 lid 2 en 3, 1:266 en 1:327), `Kinderbescherming.lean`, `Voogdij.lean`, `VoogdijBewind.lean` |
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
- 1:402a lid 3 en 1:408 lid 3: het indexcijfer der lonen en de inningskosten volgen uit een AMvB die niet in Lean staat; de cijfers zijn invoer. Hetzelfde geldt voor de beloning van 1:410 lid 2 en 1:420 lid 3 (een
  ministeriële regeling).
- 1:7 lid 5: het besluit met de gronden voor naamswijziging staat niet in Lean; of eraan is voldaan, is invoer.
- 1:383, 1:435 en 1:452 lid 7 tot en met 9, en 1:386, 1:447 en 1:460: de kwaliteitseisen (een AMvB) en de beloning (een ministeriële regeling) staan niet in Lean; de uitkomst ervan is invoer.

### Gekozen lezingen

- **1:3 lid 2 en 3**: wie pas na het einde van een huwelijk bloedverwant van de een wordt, wordt geen aanverwant van de ander (`art1_3_lid2_kindNaScheiding`).
- **1:4 lid 4**: een latere vermelding die binnen drie maanden na de beschikking is toegevoegd, werkt nooit (`art1_4_lid4_eersteDag`). Andere lezing: zij werkt vanaf de dag dat de drie maanden om zijn.
- **1:5 lid 2**: alsnog kiezen bij het huwelijk kan na een erkenning, niet na een gerechtelijke vaststelling, omdat de zin daarvóór staat. Andere lezing: ook daarna.
- **1:5 lid 2 en 7**: was het kind bij de erkenning zestien, dan kunnen de ouders ook bij hun huwelijk niet voor hem kiezen (`art1_5_lid7_zelf`). Andere lezing: wel, want lid 2 maakt geen uitzondering.
- **1:5 lid 7**: een kind van zestien kiest niet zelf bij adoptie door één persoon, omdat de tekst een betrekking "met beide ouders" eist. Andere lezing: wel, omdat het lid naar heel lid 3 verwijst.
- **1:5 lid 7 en 8**: een volgend kind van zestien dat niets verklaart, heet zoals het eerste kind (`art1_5_lid7_zwijgendVolgendKind`). Andere lezing: dan geldt de naam zonder keuze.
- **1:5 lid 8**: staat in de geboorteakte van een volgend kind al een andere naam, ook die van de moeder van voor de erkenning, dan houdt het die tot de ouders verklaren dat het heet zoals het eerste
  kind. Dat kunnen zij ook voor een kind van zestien dat zelf niets verklaart. Andere lezing: de naam van voor de erkenning telt niet als afwijkend.
- **1:5 lid 8**: is voor het eerste, geadopteerde kind alleen zijn oude naam gekozen, dan mogen de ouders voor het volgende kind kiezen. Andere lezing: dan geldt de naam zonder keuze.
- **1:5 lid 8**: alleen een "gekozen" oude naam werkt niet door. Houdt het kind zijn oude naam zonder keuze, dan heten volgende kinderen ook zo (`art1_5_lid8_nietGekozen`). Andere lezing: ook die
  naam werkt niet door.
- **1:5 lid 8**: heet een van de ouders zelf zoals de gekozen oude naam, dan werkt die naam wel door (`art1_5_lid8_nietGekozen`). Andere lezing: ook dan niet, want de zin kent geen uitzondering.
- **1:5 lid 9**: "de ouders" omvat ook de partner die volgens lid 4 of 6 meekiest.
- **1:5 lid 11**: alleen de hele naam telt. De tekst zegt niet wat er bij een combinatie van namen gebeurt (`art1_5_lid11_lezingen`).
- **1:5 lid 14**: heten beide ouders Smit, dan mag het kind Smit Smit heten (`art1_5_lid14_zelfdeNaam`).
- **1:7 lid 2**: ook de wettelijke vertegenwoordiger, zoals de voogd van een vondeling, kan om vaststelling van een onbekende naam vragen. Andere lezing: alleen de persoon zelf, want anders dan lid 1
  noemt lid 2 de vertegenwoordiger niet.
- **1:7 lid 4**: na een erkenning verandert ook een keuze bij het huwelijk van de ouders de naam van de Koning niet (`art1_7_lid4_erkenning`). Andere lezing: wel, want het lid noemt het huwelijk niet.
- **1:7 lid 7**: de twintig weken lopen vanaf het verzoek. Andere lezing: vanaf de dag dat het verzoek volledig is.
- **1:10 lid 2**: wijzen de wet en de statuten een andere zetel aan, dan gaat de wet voor. Het lid zelf geeft geen voorrang.
- **1:11 lid 2**: ook een te late verhuisaangifte geeft het vermoeden, als zij schriftelijk bij het juiste college is gedaan: dat van de nieuwe gemeente, of bij vertrek uit Nederland dat van de oude
  (`art1_11_lid2_buitenland`). Het vermoeden geldt dan pas vanaf de aangifte (`art1_11_lid2_achteraf`). Andere lezing: na de aangifte wordt vermoed dat hij er al vanaf de gemelde dag woonde.
- **1:17a lid 2**: een register mag weg vanaf dezelfde datum vijftig, vijfenzeventig of honderd jaar later. Andere lezing: pas een dag daarna.
- **1:16c**: de "algemeen erkende feestdagen" zijn die van de Algemene termijnenwet.
- **1:19a lid 2 en 1:19g lid 2**: na een geboorte of overlijden op een zeereis of internationale vlucht is er geen aangifte, omdat de akte op het afschrift van de gezagvoerder steunt (`art1_19h_lid6`,
  `Aangeversituatie.burgemeesterVan`). Andere lezing: 1:19e en 1:19h gelden ernaast, want zij maken geen uitzondering.
- **1:19a lid 2 en 1:19g lid 2**: een onjuist gegeven waarvoor de ambtenaar niets beters heeft, komt niet in de akte (`art1_19a_aanvullen`). Andere lezing: dan blijft het staan, omdat de akte het afschrift volgt.
- **1:19e**: de melding van een te late geboorteaangifte volgt de verlenging van de Algemene termijnenwet.
- **1:19e lid 5**: de bewoner is pas verplicht als iedereen die bij de geboorte was ontbreekt of verhinderd is. Andere lezing: als "een" van hen dat is.
- **1:19i lid 1 en 3**: van welke gemeente de akte van een levenloos geboren kind is, volgt overeenkomstig uit 1:19f en 1:19g (`art1_19i_lid1_burgemeester`). Andere lezing: uit 1:19 en 1:19a, zoals bij een geboorte.
- **1:19k lid 3**: op dezelfde datum zes maanden na de afgifte is de attestatie de vita niet meer geldig. Bestaat die datum niet, dan is de laatste dag van die maand de eerste ongeldige (`art1_19k_grens`).
  Andere lezing: dan is zij op die laatste dag nog geldig.
- **1:22 lid 2**: de beperkte bewijskracht geldt alleen voor een akte volgens 1:19f lid 2, niet voor die na een overlijden op een installatie op zee (lid 3). Andere lezing: ook daarvoor, omdat lid 3 lid 2 van
  overeenkomstige toepassing verklaart.
- **1:20a lid 1 en 2**: letterlijk gelezen. Een echtscheiding komt als latere vermelding aan de huwelijksakte en ook aan de geboorteakte (`art1_20a_echtscheiding`). Andere lezing: alleen aan de huwelijksakte,
  omdat lid 2 haar daar plaatst.
- **1:21 lid 1**: een beëindiging met wederzijds goedvinden van een partnerschap waarvan de akte niet in Nederland staat, wordt ingeschreven zonder gewijsde, want er is geen uitspraak
  (`art1_21_vernietiging`). Andere lezing: het lid gaat alleen over uitspraken.
- **1:25 lid 1 onder b**: "c en d" is gelezen als "of".
- **1:26b**: de rechtbank Den Haag kan een geschikte buitenlandse akte ook laten inschrijven als zij de verklaring voor recht niet geeft (`art1_26b_inAanmerking`), want het artikel zegt "bij haar beschikking".
  Andere lezing: alleen bij een verklaring, zoals 1:26a.
- **1:27a**: ook na een weigering geeft alleen de rechtbank Den Haag een last van 1:26b (`art1_27a_ambtshalve`). Andere lezing: elke rechtbank die over de weigering oordeelt.
- **1:28 lid 2**: een in Den Haag ingeschreven buitenlandse vaststelling van de geboorte (1:25g) telt ook als geboorteakte. Lid 2 noemt haar niet, maar 1:25 geldt voor haar overeenkomstig. Andere lezing: zij telt
  niet, en dan schrijft Den Haag bij de aangifte de geboorteakte alsnog in.
- **1:28 lid 3**: een niet-Nederlander moet een jaar in Nederland wonen én een jaar een verblijfstitel hebben (`art1_28_lid3_eenJaar`). Andere lezing: het jaar geldt alleen voor de woonplaats, en de titel hoeft er
  alleen bij de aangifte te zijn.
- **1:28a lid 1**: de zes maanden zijn teruggerekend vanaf de aangifte (`art1_28a_zesMaanden`). Andere lezing: vooruit vanaf de verklaring, en dan is 28 februari te vroeg voor 31 augustus.
- **1:31**: geldt voor alle paren, niet alleen voor "een man en een vrouw" (`art1_31_letterlijk`).
- **1:39 lid 2**: ook de curator bij 1:38 verliest door het verzuim van de aanzegging het recht om nietigverklaring te vragen, al spreekt het lid van "zijn toestemming" (`art1_39_lid2_nietAangezegd`). Andere
  lezing: alleen de curator bij 1:37.
- **1:41**: aanverwantschap is geen huwelijksbeletsel.
- **1:44 lid 1**: het voornemen is pas "kenbaar gemaakt" als alle gegevens die nodig zijn, zijn verstrekt; dan pas beginnen de termijnen van 1:46, 1:49 en 1:62 (`art1_44_neefEnNicht`). Andere lezing: ook een
  onvolledige melding telt.
- **1:44 lid 1 onder b**: de ambtenaar moet een toestemming van de rechter bij de griffie hebben nagevraagd voordat hij het huwelijk voltrekt, na de beschikking en uiterlijk op de trouwdag; de wachttijd loopt intussen door (`art1_44_griffie`). Andere lezing: het artikel
  noemt geen moment, dus een verzuim houdt de voltrekking niet tegen.
- **1:46 en 1:49 lid 2**: "te rekenen vanaf de datum waarop" telt de dag van de melding mee, dus op dezelfde datum een jaar (of achttien maanden) later is het te laat (`art1_46_62_venster`, `art1_49_vanafMelding`),
  net als bij 1:19k lid 3. Andere lezing: op die datum kan het nog.
- **1:48**: bij het aangaan van een partnerschap (1:80a lid 5) hoort de rechtbank het ook als de kinderen uit een vorig partnerschap komen (`art1_48_naPartnerschap`). Andere lezing: alleen bij kinderen uit een
  vorig huwelijk.
- **1:49a lid 4**: de verklaring van huwelijksbevoegdheid vervalt zes maanden na de afgifte op hetzelfde uur, want dit lid telt vanaf het "tijdstip" (`art1_49a_tijdstip`). Bestaat de datum niet, dan op de laatste
  dag van die maand.
- **1:54 lid 1**: een stuiting in de gemeente die toen was aangewezen, blijft gelden als het paar daarna een andere gemeente kiest (`art1_56_andereGemeente`). Andere lezing: dan moet opnieuw worden gestuit.
- **1:54 lid 2**: een stuiting van iemand die daartoe niet bevoegd is, is nietig, omdat hij geen hoedanigheid kan vermelden die hem de bevoegdheid geeft (`art1_54_55_inZwolle`). Andere lezing: zij houdt het huwelijk
  tegen tot zij is opgeheven.
- **1:64**: precies zes getuigen. Ook in een bijzonder huis is de voltrekking openbaar (`art1_63_64_plaats`); andere lezing: daar hoeft dat niet.
- **1:80g lid 1**: twee partners die geen Nederlander zijn en buiten Nederland wonen, kunnen bij elke gemeente omzetten, want de eerste zin stelt geen eis van nationaliteit (`art1_80g_tweeBelgen`). Andere lezing: de
  tweede zin regelt het omzetten vanuit het buitenland helemaal, en dan kan het voor hen hier niet.
- **1:82**: de plicht om te verzorgen en op te voeden geldt ook voor een kind van een van beiden, als het tot het gezin behoort (`art1_82_83_wanneer`). Andere lezing: alleen voor hun eigen kinderen.
- **1:88 lid 4**: een begunstiging in een verzekering die gebruikelijk en niet bovenmatig is, heeft geen toestemming nodig (`art1_88_lid4_begunstiging`). Andere lezing: elke begunstiging wel, hoe klein ook.
- **1:88 lid 7**: woont de andere echtgenoot buiten Nederland, dan geldt 1:88 als het huwelijksvermogensstelsel Nederlands is (`art1_88_lid7_nederland`). Andere lezing: dan geldt het artikel helemaal niet.
- **1:89 lid 1**: de drie jaar van 3:52 beginnen als de andere echtgenoot van de handeling hoort (`Beroep89.poging`). Andere lezing: bij de handeling zelf.
- **1:89 lid 3**: stuit de andere echtgenoot de verjaring, dan kan hij zich als schuldenaar ook langer verweren (`art1_89_gestuit`). Andere lezing: alleen tijdens de eerste drie jaar.
- **1:91 lid 2**: heft de rechtbank de opdracht om te besturen op, dan bestuurt de ander meteen weer, tegenover iedereen (`Bestuursopdracht91.werkt`). Andere lezing: tegen wie dat niet wist pas veertien dagen na de
  inschrijving, zoals bij de opdracht zelf.
- **1:97 lid 1**: een goed op naam van beiden besturen zij gezamenlijk (`Gemeenschapsgoed97.gewoonBestuur`). Andere lezing: ieder van beiden is bevoegd.
- **1:106**: de rechtbank moet de verlenging geven voordat de termijn afloopt (`art1_106_opTijd`). Andere lezing: het is genoeg dat er voor de afloop om is verzocht.
- **1:134**: een erflater of gever kan verrekening van zijn erfenis of gift en de vruchten uitsluiten, maar niet van goederen die ervoor in de plaats zijn gekomen, want die noemt 1:133 lid 2 wel en 1:134 niet
  (`art1_133_134_herkomst`). Andere lezing: de uitsluiting gaat op die goederen over.
- **1:135 lid 2**: deed iemand mee die zijn goederen niet vrij beheert, zonder goedkeuring van de kantonrechter, dan is de verrekening nietig, ook als de ander niet meedeed (`art1_135_lid2_samenloop`). Andere lezing: 3:195 lid 1
  gaat dan voor, en een notariële akte is alleen vernietigbaar.
- **1:136 lid 1**: is een goed voor een deel geschonken en de prijs uit te verrekenen vermogen betaald, dan telt het hele goed mee, want 1:136 kijkt alleen naar de tegenprestatie (`art1_136_deelsGeschonken`). Andere lezing: het
  geschonken deel blijft er volgens 1:133 lid 2 en 1:134 buiten. Tellen de voorwaarden het goed mee en sloot de gever verrekening uit, dan blijft alleen de gift erbuiten, voor zover zij niet al volgens 1:136 meetelt.
- **1:138 lid 2**: "jaarlijks" om een opgave vragen kan een vol jaar na de vorige keer (`art1_138_139_opgave`). Andere lezing: een keer per kalenderjaar.
- **1:141 lid 3**: het tijdvak dat op de peildatum nog loopt, telt niet als niet nageleefd; wie elk jaar afrekende en halverwege het jaar gaat scheiden, heeft geen last van het vermoeden (`art1_141_vergeten`). Een tijdvak dat toen
  al voorbij was, telt ook niet als de termijn die de voorwaarden voor de afrekening geven bij het einde van het huwelijk nog loopt (`art1_141_lid3_termijnLoopt`); zonder zo'n termijn moet er meteen na het tijdvak worden afgerekend.
  Andere lezing: elk tijdvak zonder afrekening telt.
- **1:141 lid 3**: het vermoeden en de beschrijving gelden ook na een scheiding van tafel en bed of een opheffing van de verrekenplicht, al duurt het huwelijk dan voort (`Gemeenschapseinde.huwelijkEindigtOp`). Andere lezing: alleen als het
  huwelijk zelf eindigt, want lid 6 noemt de scheiding van tafel en bed apart en lid 3 niet.
- **1:142 lid 2**: van de peildatum bij overlijden, vermissing en opheffing bij huwelijkse voorwaarden kan niet worden afgeweken, ook niet in huwelijkse voorwaarden (`art1_142_alsGemeenschap`). Andere lezing: lid 2 staat voor de
  andere gevallen alleen een lichtere vorm toe, en huwelijkse voorwaarden kunnen van alle onderdelen afwijken (1:132 lid 2).
- **1:156 lid 3**: de rechter kan ook voorwaarden stellen zonder een termijn, en omgekeerd (`art1_156_lid3_korter`). Andere lezing: alleen allebei samen, want er staat "voorwaarden en [...] een termijn".
- **1:157 lid 1**: de duur van het huwelijk loopt tot de inschrijving van de echtscheiding, zoals 1:169 lid 2 voor de scheiding van tafel en bed zegt. De helft is in dagen gerekend, en een halve dag valt weg
  (`art1_157_lid1_helft`). Andere lezingen: tot de indiening van het verzoek, of in hele maanden.
- **1:158**: zonder afgesproken termijn begint de wettelijke termijn bij de inschrijving, al noemt 1:158 het zesde lid van 1:157 niet (`art1_158_termijn`). Andere lezing: als de eerste betaling is verschuldigd.
- **1:169 lid 2**: de duur tot de inschrijving geldt ook voor de vijftien jaar van 1:157 lid 2 en 3 (`art1_169_lid2_duur`). Andere lezing: die blijft gemeten op de dag van het verzoek.
- **1:179 lid 1**: de scheiding van tafel en bed moet drie jaar hebben geduurd op de dag van de uitspraak (`art1_179_langereWeg`). Andere lezing: al op de dag van het verzoek.
- **1:182**: ook van een verlenging na de ontbinding (1:157 lid 7) gaat de hele tijd af waarin er tijdens de scheiding van tafel en bed een plicht was (`art1_182_lid7_korter`). Andere lezing: alleen wat nog niet van de
  eerste termijn is afgetrokken.
- **1:200 lid 5**: wist de vader het al voor de geboorte, dan loopt zijn jaar vanaf de geboorte (`art1_200_wistVoorGeboorte`). Andere lezing: vanaf de dag dat hij het wist.
- **1:201, 1:202b en 1:205 lid 5**: een nabestaande heeft niet meer recht dan de overledene; wie zelf niet mocht ontkennen, laat dat recht ook niet na (`Aantasting.nabestaandeKan`). Andere lezing: 1:200 lid 2 en 3
  gelden alleen voor de vader en de moeder zelf.
- **1:201 lid 2**: bij een kind dat minderjarig overleed, loopt de termijn vanaf de dag dat het meerderjarig zou zijn geworden. Andere lezing: zijn bijzondere curator had al kunnen verzoeken.
- **1:207 lid 4**: na de dood van het kind kan de moeder binnen haar eigen termijn nog verzoeken, en een verzoek dat het kind zelf deed, blijft toewijsbaar (`art1_207_kindOverleden`). Andere lezing: dan kan alleen
  nog een kind van het kind verzoeken.
- **1:208**: of er een bijdrage is en welke, hangt af van de dag van de uitspraak (`art1_208_welke`). Andere lezing: ook over de tijd ervoor, tot het overlijden van de ouder of de 21ste verjaardag, want de
  vaststelling werkt terug.
- **1:228 lid 1 onder f**: het jaar van verzorging moet vol zijn op de dag van de uitspraak en hoeft niet aaneengesloten te zijn (`art1_228_jaar`). Andere lezing: vol op de dag van het verzoek.
- **1:229 lid 4**: ook een adoptiefouder en de levensgezel die het kind later adopteert, hebben samen gezag (`art1_229_lid4_altijd`). Andere lezing: alleen wie samen adopteren.
- **1:229 lid 5**: is de omgang met een vroegere ouder voor bepaalde tijd ontzegd, dan geldt een eerdere regeling daarna weer (`art1_229_lid5_bepaaldeTijd`). Andere lezing: de ontzegging komt voor de regeling in de plaats, en er is
  een nieuwe nodig.
- **1:230 lid 2, laatste zin**: het verzoek moet uiterlijk zes maanden na de geboorte binnen zijn. Adoptie na het overlijden kan ook als zij een band met een andere ouder verbreekt. Andere lezing: dan niet, omdat de
  tweede zin de hele eerste zin opzij zet.
- **1:234 lid 3**: wat minderjarigen van zijn leeftijd gewoonlijk zelf doen, kan een kind ook als zijn ouder het had verboden (`art1_234_lid3_weigering`). Andere lezing: de weigering weerlegt de veronderstelde
  toestemming.
- **1:241 lid 6**: bij een asielkind kan de kinderrechter de voorlopige voogdij aan een aanvaarde rechtspersoon opdragen, maar ook nog aan een gecertificeerde instelling (`art1_241_lid6_keuze`). Andere lezing: "in
  afwijking van het tweede lid" zet de rechtspersoon in de plaats van de instelling.
- **1:253q lid 5**: waren twee ouders met gezamenlijk gezag allebei onbevoegd, dan vraagt een van hen het gezag terug als iemand die het alleen had (`herstelNaUitval`, `Gezin.gezagVerloren`). De tekst noemt alleen die laatste. Trouwen
  de ouders voor het eerst nadat de moeder het gezag alleen had en door onbevoegdheid verloor, dan hebben zij het volgens 1:251 lid 1 samen zodra zij bevoegd is. Andere lezing: ook dan beslist eerst de rechter.
- **1:253s lid 3**: een onherroepelijke beslissing over een maatregel binnen de termijn van de afwijzing maakt die termijn niet korter (`art1_253s_lid3_zesMaanden`). Andere lezing: de afwijzing eindigt dan meteen.
- **1:253t lid 5**: "een ouder en de ander" is letterlijk gelezen: ook de naam van de ouder zonder gezag kan met die van de ander worden gecombineerd (`art1_253t_lid5_namen`). Andere lezing: alleen die van de ouder met
  gezag.
- **1:253v lid 2**: beheert een ander alleen bepaalde goederen (1:253i lid 4 onder c), dan geldt 1:253i alleen voor die goederen niet (`art1_253v_lid2_perGoed`). Voert de andere
  ouder het hele bewind (onder a), dan vervalt 1:253i naar de letter helemaal, ook de regel dat de ouder en de ander het kind samen vertegenwoordigen. Andere lezingen: bij onder c geldt het voor geen enkel goed; bij onder a
  blijft het gelden voor de vertegenwoordiging.
- **1:256 lid 1**: de asielaanvraag "is ingediend" zolang er nog niet op is beslist, gemeten op de dag dat de kinderrechter het kind onder toezicht stelt (`AanvaardeRechtspersoon.toezichtOp`). Andere lezing: elke
  aanvraag telt, ook als er alleen nog beroep loopt.
- **1:258 en 1:265c lid 1**: "ten hoogste een jaar" loopt tot en met dezelfde datum een jaar later (`art1_265c_plank`). Andere lezing: tot en met de dag ervoor, omdat de eerste dag meetelt.
- **1:265b lid 1**: eindigt het toezicht, dan eindigt een gewone machtiging ook, omdat zij is gegeven aan de instelling die het toezicht uitvoert (`art1_265b_zonderToezicht`). Een machtiging voor gesloten jeugdhulp loopt
  door, want die kan ook rusten op voogdij van een instelling (6.1.2 lid 3 Jeugdwet) en 6.1.12 Jeugdwet noemt het einde van het toezicht niet. Andere lezing: ook zij eindigt, tenzij de instelling voogd wordt.
- **1:265c lid 1**: een machtiging voor gesloten jeugdhulp duurt hoogstens een jaar, ook als het kind eerst voorlopig onder toezicht stond (`art1_265b_lid3_vervalt`), omdat 6.1.12 lid 2 Jeugdwet die uitzondering niet kent. Andere
  lezing: de voorlopige maanden tellen ook dan niet mee, want 6.1.2 lid 6 Jeugdwet stelt haar gelijk aan een machtiging van 1:265b.
- **1:265g lid 2**: de instelling kan alleen tijdens het toezicht om wijziging van de regeling vragen (`art1_265g_ouder`); daarna gelden 1:253a en 1:377e. Andere lezing: ook daarna, want lid 2 noemt geen einde.
- **1:265j lid 3**: toezicht en uithuisplaatsing hebben allebei twee jaar geduurd (`art1_265j_tweeJaar`). Andere lezing: het toezicht twee jaar, en het kind is nu uit huis.
- **1:265d lid 1**: moet de instelling de plaatsing volgens 1:265i lid 3 uitvoeren, dan kan zij haar niet zelf beëindigen (`art1_265i_weigering`). Andere lezing: die bevoegdheid blijft ernaast bestaan.
- **1:268 lid 5**: wordt het tijdige verzoek tot beëindiging afgewezen of ingetrokken, dan eindigt de schorsing, maar niet voor de drie maanden om zijn (`art1_268_lid5_tijdig`). Andere lezing: zij loopt door tot de rechter
  haar opheft, want de tekst noemt dan geen einde.
- **1:277 lid 2**: het gezag is alleen aan de andere ouder "opgedragen" als de rechtbank dat deed (1:274 lid 2), niet als hij na gezamenlijk gezag vanzelf alleen doorging (`art1_277_lid2_grond`). Andere lezing: ook dan.
- **1:292 lid 2**: noemt een ouder een persoon en een rechtspersoon samen, dan blijft de aanwijzing van de persoon over (`art1_292_stichting`). Andere lezing: dan geldt de hele aanwijzing niet.
- **1:292 lid 4**: zijn testament en aantekening van dezelfde dag en is niet bekend welke het laatst was, dan telt het testament (`art1_292_geldende`). Andere lezing: geen van beide heeft voorrang. Staat vast welke later op die dag kwam, dan telt die.
- **1:297 lid 3**: letterlijk gelezen: de tijdelijke voogd krijgt alleen ontslag als dat voor het kind noodzakelijk is (`art1_296_lid2_wie`). Andere lezing: ontslag, tenzij het belang van het kind zich verzet.
- **1:331 lid 2**: zijn beide voogden geschorst of was er maar een, dan krijgt een instelling de voorlopige voogdij, zoals bij ouders (1:268 lid 3); 1:331a gaat daarvan uit (`art1_331_beiden`). Andere lezing: 1:331
  regelt dat niet, en de voorlopige voogdij moet apart worden gevraagd (1:241).
- **1:331a en 1:332a**: de grond van 1:255 is wel vereist, al noemen de artikelen die niet, en toezicht kan alleen bij een natuurlijk persoon als voogd (1:326 lid 1, `art1_334_geenGat`). Andere lezing: na 1:332a ook bij een
  instelling als voogd.
- **1:339 lid 1**: heeft een van de kinderen meer dan € 11.250, dan moet er voor alle kinderen een boedelbeschrijving komen (`art1_339_tweeKinderen`). Andere lezing: voor de andere kinderen volstaat een verklaring.
- **1:359 lid 3**: de twee maanden voor bezwaren lopen vanaf de ontvangst van het afschrift (`art1_359_bezwaarTot`). Andere lezing: vanaf de indiening van de rekening.
- **1:365 onder d**: "die hij niet te diens name heeft doen stellen" slaat alleen op de toondereffecten (`art1_365_opNaam`). Andere lezing: ook op spaarbankboekjes en gelden.
- **1:370 lid 2**: wat de kantonrechter ten laste van de voogden brengt, rust bij twee voogden op ieder voor het geheel; het kind krijgt het een keer (`art1_370_lasten`). Andere lezing: ieder de helft (6:6 lid 1).
- **1:377b lid 3**: alleen een ouder kan een beslissing over informatie laten wijzigen, zoals 1:377b zelf zegt (`art1_377e_weekend`). Andere lezing: ook een ander met een nauwe persoonlijke betrekking, die 1:377e noemt.
- **1:377b lid 3**: laat de rechter de informatieplicht buiten toepassing, dan geldt daarvoor 1:377e lid 2 en 3 zoals voor een ontzegging van omgang (`art1_377e_weekend`). Andere lezing: alleen 1:377e lid 1 past
  daar.
- **1:377e lid 3**: ontzegging voor onbepaalde tijd telt als "twee jaar of meer". De langere wachttijd geldt alleen voor "de ouder", niet voor de biologische ouder die lid 2 apart noemt (`art1_377e_doding`). Andere
  lezing: ook voor hem.
- **1:381 lid 4**: wie onder curatele staat en in de zorg niet bevoegd is, is onbekwaam (3:32), omdat 1:381 lid 4 niet naar 1:457 verwijst (`Curandushandeling.zorg`). Andere lezing: hij is alleen onbevoegd, zoals
  onder mentorschap.
- **1:382**: staat iemand om beide gronden onder curatele, dan gelden de strengere regels van de toestand (`bepalendeGrond`). Andere lezing: hij blijft bekwaam tot familierechtelijke handelingen, omdat hij ook
  wegens misbruik onder curatele staat.
- **1:383 lid 3, 1:435 lid 4 en 1:452 lid 4**: kan de partner niet worden benoemd, dan heeft de naaste familie voorkeur (`benoemingsvolgorde_huisarts`). Andere lezing: dan heeft niemand voorkeur, omdat de zin
  over de partner wel van toepassing is.
- **1:383 lid 7, 1:435 lid 7 en 1:452 lid 7**: bij "drie of meer personen" telt de nieuwe benoeming mee. Andere lezing: alleen wie al benoemd is.
- **1:384, 1:448 lid 4 en 1:461 lid 4**: tot de dag van de vernietiging loopt de maatregel (`art1_384_naVernietiging`, `maatregel_vernietigd`). Andere lezing: de vernietiging werkt terug,
  behalve voor wat de curator, bewindvoerder of mentor deed of goedvond.
- **1:385 lid 1**: de taak van de curator eindigt door zijn dood, al staat dat er niet; het volgt uit de nazorg door zijn erfgenamen (1:448 lid 3). Bij zijn faillissement, schuldsanering of
  curatele moet de kantonrechter hem ontslaan en rust de nazorg op hemzelf (`nazorg_overlijden`). Andere lezing: ook dan eindigt zijn taak vanzelf en gaat de nazorg naar zijn eigen curator of bewindvoerder, die
  1:448 lid 3 in dezelfde zin noemt. Derde lezing: de kantonrechter moet hem wel ontslaan, maar daarna rust de nazorg op die curator of bewindvoerder; anders heeft die zin voor de curator hier geen betekenis.
- **1:385 lid 2, 1:446a en 1:459 lid 3**: een feit van betekenis "terstond" melden is op dezelfde dag.
- **1:386 lid 1 met 1:341**: een vordering die de curator niet opgaf, kan hij pas na de curatele uitoefenen, en zonder rente over die tijd (`art1_386_eigenBelang`). Andere lezing: die grens ontbreekt, want de betrokkene
  is al meerderjarig.
- **1:389 lid 3, 1:449 lid 3 en 1:462 lid 3**: verlenging kan alleen worden gevraagd zolang de maatregel niet is afgelopen (`verlengen_teLaat`). Andere lezing: het lid noemt geen uiterste dag.
- **1:397**: onderhoudsplichtigen dragen bij naar draagkracht; hoe zwaar hun verhouding tot de gerechtigde weegt, blijft een oordeel van de rechter. Binnen een rang van 1:400 zegt de wet niet hoe de rechter verdeelt.
- **1:402a lid 2**: een bedrag dat op 1 januari zelf is vastgesteld, stijgt die dag niet mee (`art1_402a_opDeDag`). Andere lezing: wel, want het lid zondert die dag niet uit.
- **1:406 lid 2**: ook tegelijk met een gezagsbeslissing bepaalt de rechtbank het bedrag alleen op verzoek van de andere ouder of de voogd, omdat het lid spreekt van "het in het vorige lid bedoelde bedrag"
  (`art1_406_reeds`). Andere lezing: zij kan het dan ook ambtshalve.
- **1:408 lid 4**: de zes maanden zijn teruggerekend vanaf het verzoek (`art1_408_zesMaanden`), zoals bij 1:28a. Andere lezing: vooruit vanaf de tekortkoming, en dan is 29 februari te vroeg voor 31 augustus.
- **1:408 lid 5**: tot de veertiende dag na de brief kan het LBIO niets innen (`art1_408_brief`). Andere lezing: alleen de inning met kosten moet wachten, omdat de eerste zin spreekt van "invordering met verhaal van
  kosten".
- **1:412 lid 3**: de termijnen van 1:423 lopen hier vanaf de dag van de machtiging, want een akte van overlijden is er niet (`art1_412_broer`). Andere lezing: vanaf de dag waarop de goederen in bezit zijn genomen.
- **1:414 lid 3**: zijn er aanwijzingen dat de vermiste na het laatste bericht nog leefde, dan geldt de dag na die waarop hij volgens die aanwijzingen nog leefde (`art1_414_naBericht`). Andere lezing: de rechtbank
  kiest de dag vrij.
- **1:419**: de plicht om stukken ter griffie neer te leggen vervalt niet na vijf jaar, omdat 1:418 lid 7 alleen gaat over "de in dit artikel genoemde verplichtingen" (`ErfgenaamPlicht.geldt`). Andere lezing: zij
  vervalt met de plichten waar zij bij hoort.
- **1:420 lid 1**: een bewind kan alleen wegens een plicht die nog geldt (`art1_420_waarom`). Andere lezing: genoeg is dat zij gold toen zij werd geschonden.
- **1:427 lid 2**: "zo mogelijk" slaat op alles wat erna komt (`art1_427_zonderDag`). Andere lezing: alleen op de plaats van het overlijden.
- **1:432a lid 4**: de bewindvoerder bericht het college over elk bewind zolang het artikel van toepassing is (`Gemeenteadvies.berichtVoor`). Andere lezing: alleen als de stukken naar het college moeten.
- **1:434 lid 2 en 1:451 lid 5**: is het voor de meerderjarigheid uitgesproken, dan werkt het vanaf die dag, ook als de beschikking een later tijdstip noemt (`werktVanaf_achttien`). Andere lezing: dan vanaf dat tijdstip.
- **1:435 lid 10 en 1:452 lid 10**: is de maatregel voor de meerderjarigheid uitgesproken, dan begint de taak van de bewindvoerder of mentor toch de dag na verzending (`werktVanaf_achttien`). Andere lezing: samen met
  de maatregel, als de betrokkene achttien wordt.
- **1:441 lid 3**: een doorlopende machtiging kan niet voor een verdeling, omdat het lid alleen "het vorige lid" noemt (`art1_441_schikkenTot`). Andere lezing: wel, omdat 1:441 lid 4 naar lid 2 verwijst.
- **1:448 lid 3**: ook de bewindvoerder over de goederen van de gewezen bewindvoerder heeft alleen nazorg als hij van het bewind weet (`nazorg_overlijden`). Andere lezing: die eis geldt alleen voor de gevallen
  van lid 1 onder c.
- "Binnen een jaar na" een dag loopt tot en met dezelfde datum een jaar later. Voor "te rekenen vanaf de datum" geldt dat niet; zie 1:19k, 1:46 en 1:49, en 1:413 ("te rekenen van").

Open normen ("in het belang van het kind", "klemmende redenen", "gewichtige redenen") en feiten zijn invoer.

### Nagekeken in Boek 1

Op 31 december 2026: elk lid van de geldende artikelen, door een lezer die de regels niet schreef. De herstelde regels zijn daarna nog twee tot vier keer door een ander gelezen. "Zonder regel" telt leden, zinnen en
onderdelen die alleen in een toelichting stonden of nergens. Curatele, bewind en mentorschap delen regels, dus daar is een deel dubbel geteld.

| Artikelen | Leden | Fout in de eerste lezing | Zonder regel | Belangrijkste |
|---|---|---|---|---|
| 1:1–1:15 | 48 | 14 | 11 | de oude naam van een geadopteerd kind ging over op volgende kinderen (1:5 lid 8); een te late naamskeuze telde (1:5 lid 5); tegen de geboorteakte kon geen tegenbewijs (1:6) |
| 1:16–1:19k, 1:22–1:24b | 98 | 22 | 16 | laat de vader de aangifte na, dan kwam de burgemeester nooit (1:19e lid 6); een onbekende dag van overlijden telde niet (1:19f lid 2); een verminkte akte werd niet vervangen (1:18d) |
| 1:20–1:21, 1:25–1:29f | 69 | 15 | 31 | een akte van een onbevoegde buitenlandse instantie werd ingeschreven (1:25); 1:25c gold ook voor wie hier is geboren; de maatstaf van 1:227 lid 4 ontbrak (1:28c lid 3) |
| 1:30–1:80g | 93 | 26 | 9 | de curator van de verkeerde partij kon stuiten (1:51 lid 2); toestemming gold al tijdens de beroepstermijn (1:39); een partnerschap kon ondanks stuiting en wachttijd worden geregistreerd (1:80a) |
| 1:81–1:113 | 95 | 33 | 23 | een ontheffing werkte voor oude schulden (1:86); verweer bleef na drie jaar altijd open (1:89 lid 3); erfgenamen kregen geen eigen termijn (1:105) |
| 1:114–1:183 | 104 | 27 | 25 | vergoeding zonder schade of ingeschreven beschikking (1:164); een ingetrokken gezamenlijk verzoek werd toegewezen (1:182); één maatstaf voor twee soorten wangedrag (1:179 en 1:180) |
| 1:197–1:232 | 71 | 20 | 7 | herroeping wiste ook een eerdere adoptie (1:232); wie de verwekker nog niet kon vinden, was al te laat (1:207 lid 3); de verklaring over de donor was niet nodig (1:198) |
| 1:233–1:253y | 152 | 29 | 33 | na erkenning verdween een voogd en kreeg de moeder het gezag (1:251b en 1:253b); een te laat verzoek verlengde de afwijzing (1:253s lid 3); voorlopige voogdij zonder verzoek (1:241) |
| 1:254–1:278 | 90 | 14 | 31 | naar de rechter voordat er iets was beslist (1:264 en 1:265); contact beperken terwijl het kind thuis woont (1:265f); geen advocaat bij beëindiging van gezag (1:265k) |
| 1:279–1:336a | 75 | 18 | 20 | vielen beide voogden uit, dan ging er toch één door (1:297, 1:324 en 1:331); voogdij begon voor het overlijden van de ouder (1:280) |
| 1:337–1:377g | 104 | 21 | 30 | kwijting van voor de rekening was niet meer vernietigbaar (1:375); een nieuwe beslissing over omgang kon een dag te vroeg (1:377e); kosten waren alles of niets (1:360 en 1:372) |
| 1:378–1:391, 1:450–1:462 | 93 | 29 | 26 | toestemming van de curator maakte ook de verkoop van het huis geldig, hoewel hij daarvoor zelf een machtiging nodig heeft (1:381 lid 3); een geldige handeling was vernietigbaar (1:457) |
| 1:392–1:430 | 105 | 16 | 24 | vermist verklaard na twee maanden (1:414); twintig jaar geteld tot het bewijs (1:423 lid 3); een termijn op onjuiste gegevens was niet te wijzigen (1:401) |
| 1:431–1:449 | 74 | 27 | 26 | een schuld van voor het bewind was onverhaalbaar (1:440); wie het bewind had moeten kennen, was beschermd (1:442); de opbrengst werd uitgekeerd terwijl zij onder bewind blijft (1:446) |

De volgende lezingen vonden nog ongeveer honderd fouten, bijna alle in regels die net waren hersteld, en per ronde minder. Vrijwel elke fout is hersteld met een stelling die haar vangt.

Daarna rekende Boek 1 met de herstelde regels van Boek 3. Een lezing daarvan vond nog vijf fouten: bij 1:135 (de goedkeuring van de kantonrechter en een overgeslagen erfgenaam), 1:375 (zonder eindrekening verliep de termijn toch, en een
eenzijdige kwijting was te vernietigen zonder de voogd te bereiken) en 1:89 met 1:375 (stuiting en een eerdere vernietiging). Bij 1:141 lid 6 en 1:377 telde de schrikkeldag niet mee.

Op 1 januari 2027 zijn 1:17a, 1:17b en het archiefdeel van 1:23b opnieuw gelezen, na de wijziging door Stb. 2026, 149: vijf leden, één fout (een gemeente zonder archivaris kon toch een afschrift uit het archief geven, nu
`art1_23b_zonderArchivaris`). BREEK1

Breekproef met alle veranderingen die `tools/breek.py` kent. De laatste kolom komt uit een nieuwe, volledige ronde aan het eind. Die vond nog een gat: niets
bewees dat voorwaarden zonder instemming van de curator gelden tot zij worden vernietigd (1:118, nu `art1_118_totVernietiging`).

| Bestand | Geprobeerd | Eerst gemist | Na nieuwe stellingen |
|---|---|---|---|
| `Verwantschap.lean` | 37 | 1 | 1 |
| `Naam.lean` | 126 | 11 | 3 |
| `Naamgebruik.lean` | 15 | 1 | 0 |
| `Woonplaats.lean` | 21 | 2 | 0 |
| `BurgerlijkeStand.lean` | 149 | 16 | 10 |
| `GeboorteEnOverlijden.lean` | 120 | 14 | 2 |
| `LatereVermeldingen.lean` | 212 | 8 | 1 |
| `Vondeling.lean` | 2 | 0 | 0 |
| `BeedigdeVerklaring.lean` | 6 | 0 | 0 |
| `HuwelijkVereisten.lean` | 57 | 13 | 2 |
| `HuwelijkVoltrekking.lean` | 148 | 9 | 1 |
| `Nietigverklaring.lean` | 65 | 15 | 2 |
| `GeregistreerdPartnerschap.lean` | 70 | 7 | 1 |
| `RechtenEchtgenoten.lean` | 138 | 12 | 2 |
| `Gemeenschap.lean` | 218 | 18 | 2 |
| `HuwelijkseVoorwaarden.lean` | 153 | 11 | 1 |
| `Echtscheiding.lean` | 133 | 21 | 2 |
| `Afstamming.lean` | 170 | 22 | 1 |
| `Adoptie.lean` | 140 | 41 | 18 |
| `Adoptiegevolgen.lean` | 27 | 1 | 1 |
| `Minderjarigheid.lean` | 4 | 0 | 0 |
| `Minderjarigen.lean` | 113 | 11 | 0 |
| `OuderlijkGezag.lean` | 233 | 25 | 2 |
| `GezagKoppelingen.lean` | 29 | 4 | 0 |
| `Kinderbescherming.lean` | 334 | 40 | 8 |
| `CurateleEnGezag.lean` | 39 | 6 | 0 |
| `Voogdij.lean` | 172 | 14 | 6 |
| `VoogdijBewind.lean` | 244 | 17 | 9 |
| `Omgang.lean` | 62 | 2 | 1 |
| `Curatele.lean` | 66 | 7 | 4 |
| `Kwaliteitsstukken.lean` | 3 | 0 | 0 |
| `Beschermingsmaatregelen.lean` | 211 | 19 | 2 |
| `Levensonderhoud.lean` | 159 | 25 | 5 |
| `Vermissing.lean` | 164 | 22 | 2 |
| `Beschermingsbewind.lean` | 117 | 4 | 0 |
| `Mentorschap.lean` | 36 | 2 | 0 |
| Samen | 3993 | 421 | 89 |

"Geprobeerd" telt de laatste ronde, met de veranderingen die geen geldige Lean opleveren. Wat overblijft, zijn twee soorten:

- Tien lidnummers in de lijst van maatregelen van bestuur (`StandAmvb.grondslag`). Een verkeerd nummer is wel een fout, maar een stelling zou de lijst alleen overtypen. Ze zijn met de hand naast de wet gelegd en kloppen.
- De rest maakt geen verschil voor de uitkomst: een einddag die er altijd is, een datum in een voorbeeld, een geval dat de voorwaarde ernaast al uitsluit, of een gegeven dat bij deze regel niet meetelt. Bij 1:253w is er alleen verschil als
  het gezag op dezelfde dag begon en eindigde. Dat is een oordeel, geen bewijs.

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
| 7 Gemeenschap | 3:166–3:200 | `Gemeenschap.lean`, `Verdeling.lean` (3:179 lid 3, 3:181 lid 2 en 3:195–3:200) |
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

- **3:7**: erfpacht geldt net als opstal als afhankelijk recht als zij zo is verleend; de wet noemt die mogelijkheid alleen bij opstal (5:101 lid 2).
- **3:10**: huur, pacht en bruikleen zijn geen beperkte rechten en tellen als vordering op naam. Zij worden zo geleverd (3:94) en verjaren in tien jaar (3:99), ook als het om een roerende zaak gaat.
- **3:11**: wie twijfelde en na voldoende onderzoek gerust mocht zijn, is te goeder trouw. Onderzoek dat onmogelijk was, telt niet als onderzoek. Dit werkt door in 3:86 lid 2, 3:238 lid 2 en 5:131 lid 4.
- **3:15i**: zolang de zes maanden voor de balans lopen, is een ontbrekende balans geen overtreding.
- **3:17 lid 1 onder e**: de griffier kan verklaren op de dag waarop de drie maanden vol zijn. Andere lezing: pas de dag erna. Een ingesteld rechtsmiddel is altijd in te schrijven; "mits" slaat alleen op de uitspraak.
- **3:21 lid 2**: twee hypotheken van verschillende houders gelden als onverenigbare rechten.
- **3:29 lid 3 en 5:32 lid 4**: de ruimere verzettermijn geldt alleen bij betekening aan een ingeschreven verweerder. Is een bevel van de rechter over de betekening niet nageleefd, dan geldt gewoon art. 143 Rv.
- **3:32 met 1:381 lid 3**: beschikt iemand onder curatele over een registergoed, effect of hypothecaire vordering, dan geldt dat als een handeling waarvoor de curator een machtiging nodig heeft, tenzij de handeling zelf een uitzondering noemt (`Curandushandeling.voorSoort`). Voor de verkoop van een ander goed moet de handeling zelf `.beschikken` noemen.
- **3:37 lid 3**: komt een verklaring door toedoen van de ontvanger niet of te laat aan, dan werkt zij vanaf de dag waarop zij anders was aangekomen.
- **3:37 lid 5**: kwam de verklaring door toedoen van de ontvanger nooit aan, dan moet de intrekking er zijn op de dag waarop zij was aangekomen. Andere lezing: elke intrekking is dan op tijd.
- **3:45 lid 3 en 4**: eerst gaat eraf waarvoor de begiftigde niet meer is gebaat, daarna is het tekort van de schuldeiser de grens.
- **3:46**: "tot in de derde graad" is tot en met de derde graad. Dezelfde datum een jaar eerder valt nog binnen het jaar; wie precies een jaar geleden aftrad, telt niet meer mee (lid 4). De gelijkstelling van lid 5 geldt voor een keten van elke lengte.
- **3:46 lid 1 onder 5° d**: de persoon moet in beide rechtspersonen zelf deelnemen; één aandeel is genoeg als hij met zijn kring de helft haalt.
- **3:52 lid 1 onder a**: hoorde de wettelijke vertegenwoordiger niets, dan loopt de termijn vanaf het einde van de onbekwaamheid. Hoort hij het pas na dat einde, dan telt ook dat einde. De stoornis van 3:34 valt onder d.
- **3:55**: bevestigen kan later op de dag waarop de verjaring begint. Wie binnen de termijn van lid 2 voor bevestiging kiest, bevestigt volgens lid 1; een eerdere vernietiging blijft staan.
- **3:58 lid 3**: "inmiddels" is na de handeling en vóór de bekrachtiging; op die dagen zelf is de volgorde invoer.
- **3:62 lid 2**: "niettemin" zet een uitdrukkelijke uitsluiting door de volmachtgever niet opzij.
- **3:67 lid 1**: de termijn uit de wet gaat voor die uit de overeenkomst, en die voor het gebruik.
- **3:69 lid 4**: na de gestelde termijn kan bekrachtigen alleen als wie haar stelde daarmee instemt. De tekst zegt dat niet.
- **3:76 lid 1 onder a**: een bekendmaking volgens 3:75 lid 2 valt hieronder.
- **3:78**: noemt 3:76 en 3:77 niet. Bij een andere vertegenwoordiger werkt het einde dus tegenover iedereen, behalve wie 3:36 beschermt; 3:75 lid 2 neemt ook dat beroep weg. Andere lezing: de titel zwijgt.
- **3:81 lid 1**: de duur houdt de vestiging niet tegen; het nieuwe recht eindigt uiterlijk met het moederrecht, tenzij de wet de eigenaar laat instemmen (5:84 en 5:93).
- **3:83**: een verbod op alleen verpanden werkt ook tegen de pandhouder (3:98). Gebruik en bewoning, pand, hypotheek en erfdienstbaarheid zijn niet los over te dragen; afstand vraagt geen overdraagbaarheid.
- **3:84 lid 3**: raakt alleen de titel van overdracht, niet de vestiging van pand, hypotheek of een ander beperkt recht.
- **3:83 lid 3**: alleen een afspraak wijkt; de wet of de aard van het recht kan een handelsvordering nog onoverdraagbaar maken.
- **3:86 en 3:88**: bij een aandeel of beperkt recht beslist het goed waar het op rust (3:96 en 3:98), behalve bij pand op een zaak of papier (3:238). 3:88 kan ook gelden voor een roerende zaak die met een akte wordt geleverd; zo ook bij 4:168 lid 2.
- **3:86 lid 2**: geldt bij overdracht, niet bij vestiging van een nieuw recht. Andere lezing: via 3:98 ook bij vestiging.
- **3:87 en 3:87a**: de drie jaar van 3:87 tellen als die van 3:86 lid 3; de lijst van 3:87a lid 1 geldt niet voor een vordering volgens 3:86a lid 2.
- **3:89 lid 2 en 3**: met een onvolledige akte is er niet geleverd.
- **3:94 lid 3 en 3:239 lid 4**: goede trouw is nodig bij de akte en bij de mededeling. Andere lezing: alleen bij de mededeling.
- **3:86 lid 3**: de drie jaar lopen tot en met dezelfde datum als de diefstal; die dag zelf telt dus niet mee.
- **3:94 lid 5 en 3:239 lid 5**: een mondelinge mededeling heeft bij een handelsvordering geen gevolg (3:39). Andere lezing: het is een ordevoorschrift.
- **3:99**: voor een beperkt recht of aandeel telt het goed waar het op rust. Wie pas later te goeder trouw wordt, begint daarmee geen verjaring. Begin op de dag van aanwijzing telt als erna (lid 2).
- **3:104 lid 1**: een verlengingsgrond wordt getoetst aan het einde van de drie of tien jaar.
- **3:118 lid 2**: "eenmaal" hoeft niet het begin van het bezit te zijn.
- **3:119 lid 2**: een verkrijging op dezelfde dag telt als nadien.
- **3:120 lid 3**: opschorten kan niet voor kosten van na het inroepen, want daarvoor geldt 3:121.
- **3:124**: afgedragen vruchten gaan niet van de vergoeding van de houder af.
- **3:170 lid 1**: onderhoud dat een deelgenoot niet zelfstandig hoeft te doen, telt als beheer.
- **3:171**: onder bewind procedeert alleen de bewindvoerder, tenzij de regeling anders bepaalt. De verjaring stuiten kan hij, en ook iedere deelgenoot (3:170 lid 1). Andere lezing: een deelgenoot kan ook zelf procederen.
- **3:175 lid 3**: geldt ook bij uitwinning van een aandeel in het geheel.
- **3:178 lid 5**: een afspraak bindt alleen wie meedeed en wie daarna van hem verkrijgt, ook op de dag van de afspraak.
- **3:178 lid 3 en 5**: van een te lange uitsluiting van verdeling blijft het toegestane deel over. Andere lezing: zij is helemaal nietig.
- **3:180**: een afspraak om niet te verdelen bindt een schuldeiser niet, omdat het artikel alleen 3:178 lid 3 noemt. De aard van de gemeenschap houdt hem wel tegen. "Niet verder dan nodig" betekent dat geen van de goederen gemist kan worden.
- **3:188 lid 3**: drie jaar vanaf de laatste van de twee momenten.
- **3:212 en 3:215**: wie mag verteren, mag ook beschikken; bezwaren telt als vervreemden, ook bij 3:223. De bewindvoerder moet altijd meewerken, ook als de hoofdgerechtigde instemt.
- **3:217 lid 3**: weigeren treft de hele huur; voor bedrijfsruimte geldt alleen de grens van vijf jaar.
- **3:219**: "eveneens" betekent dat de vruchtgebruiker stemt in plaats van de hoofdgerechtigde.
- **3:221 lid 3**: de voorschriften van de rechtbank gaan voor de genoemde artikelen. Andere lezing: zij gelden ernaast.
- **3:226 lid 4**: verhuren kan ook niet met toestemming van de eigenaar. Andere lezing: samen kunnen zij het wel (3:207 lid 2).
- **3:227 lid 1**: alleen een vordering tot betaling van geld telt, ook een toekomstige schadevergoeding.
- **3:233**: zolang het goed de vordering dekt, is de waarborg niet in gevaar.
- **3:210 lid 3 en 3:222**: sluit de akte het innen door de vruchtgebruiker uit, dan mag geen van beiden het alleen. Wat na het einde van het vruchtgebruik wordt betaald, valt buiten 3:222.
- **3:237 lid 2 en 3**: de verklaring over andere rechten moet kloppen; bij meer pandrechten is goede vrees niet genoeg om afgifte te eisen.
- **3:239 lid 3 en 3:246 lid 3**: een mededeling door wie daartoe niet bevoegd was, telt niet. Deelt alleen een lagere pandhouder mee, dan blijft de pandgever innen.
- **3:252**: de Algemene termijnenwet verlengt de wettelijke dag niet (art. 7A:2031 lid 1) en een afgesproken termijn ook niet.
- **3:249**: drie volle dagen tussen aankondiging en verkoop.
- **3:260**: ook de keuze van woonplaats is een voorwaarde voor een geldige hypotheek. Andere lezing: alleen een ordevoorschrift.
- **3:262**: wisselen twee hypotheken vaker van rang, dan telt de laatste wissel.
- **3:263 lid 2**: het maximumbedrag van de hypotheek telt als vermeld maximum; is het beding nietig, dan geldt lid 1.
- **3:264 lid 5**: een hospita heeft in de eerste negen maanden geen verlof nodig.
- **3:264 lid 7**: de vergoeding van de huurder komt meteen na de laatste hypotheek waartegen hij zijn recht niet kon inroepen. Vergoedingen op dezelfde plaats delen naar evenredigheid.
- **3:267a**: de hypotheekgever moet ook bij een winkel bezichtiging dulden.
- **3:268 lid 2 en 3:274 lid 4**: de hypotheekgever hoeft geen belang aan te tonen; bij vermenging hoeft de verklaring niet te zijn ingeschreven.
- **3:277 lid 2**: eerst wordt naar de wettelijke rang verdeeld; daarna gaat het deel van wie zich bij een bepaalde ander achterstelde naar die ander, tot diens vordering vol is. Voor derden verandert er niets. Noemen de achtergestelden niet dezelfde schuldeisers of is een genoemde zelf achtergesteld, dan geeft Lean bij een tekort geen bedrag; dat is een grens van het model.
- **3:287 lid 2 en 3:284 lid 3**: latere kosten tot behoud gaan voor het slachtoffer. Andere lezing: het slachtoffer gaat voor.
- **3:292**: het retentierecht heeft dezelfde rang als kosten tot behoud (3:284). De wet regelt die samenloop niet.
- **3:294**: na terugkeer van de schuldenaar telt de macht over de zaak vanaf die dag.
- **3:305a lid 2 onder a**: of niet-uitvoerende bestuurders als toezichthoudend orgaan tellen, is invoer. De toelichting (Kamerstukken II 36 638, nr. 3) zegt dat de bestaande praktijk kan doorgaan.
- **3:301**: het artikel gaat over de uitspraak in plaats van een akte (3:300 lid 2). Of het ook voor lid 1 geldt, blijft open.
- **3:305a lid 3 onder c, lid 5 en 6:240 lid 4**: de Algemene termijnenwet verlengt de twee weken en de acht dagen. Lid 5 geldt ook voor een kleine stichting; in het register van lid 7 horen alleen vorderingen van een stichting of vereniging.
- **3:305a lid 6**: representativiteit en de eis over de financier blijven ook in het lichte regime gelden. Bij de grond voor het lichte regime gaat het om de aard van de vordering, ook die van de personen.
- **3:305d lid 1 onder c**: rectificatie kan alleen naast een bevel ("tevens").
- **3:310 lid 4**: de dag van overlijden telt nog mee.
- **3:310b lid 1 en 3:310c lid 2**: bezitsverlies op de dag van de aanwijzing telt als erna; kerkelijk bezit op een inventaris hoeft geen openbare collectie te zijn.
- **3:314 lid 2**: het vroegste van de twee beginpunten telt.
- **3:316 lid 2**: een nieuwe eis van vóór het einde van het eerste geding telt niet.
- **3:310 lid 2**: "de laatste daardoor veroorzaakte bodembeweging" is de laatste van de hele gaswinning, ook als die dit huis niet raakte.
- **3:323 lid 3**: de twintig jaar gelden alleen als de hypotheek er was voordat de verjaring, met stuiting en verlenging, was voltooid.
- **3:324 lid 2 en 4**: na een aantasting blijft de verjaring van de hoofdveroordeling de grens, tenzij die dan al voorbij is terwijl de bijkomende veroordeling zelf langer liep, door stuiting, verlenging of een hypotheek. Andere lezing: de grens blijft altijd.
- **3:324 lid 3**: een bedrag dat pas na de uitspraak vervalt, verjaart vanaf die vervaldag. De tekst zegt dat niet.
- **3:319 lid 2**: de "oorspronkelijke" termijn is de korte. Dat maakt alleen bij 3:310a verschil.
- **8:93 Awb met 3:310**: ook de twintig jaar beginnen pas als het besluit is vernietigd.
- "Binnen" of "na verloop van" een aantal jaren loopt tot en met dezelfde datum. Begint de termijn na 28 februari op 1 maart, dan telt een schrikkeldag aan het einde mee (`termijnEinde`). Een termijn van zes maanden (3:316 lid 2, 3:317 lid 2 en 3:320) loopt tot dezelfde datum zes maanden later. Bedragen zijn hele centen, naar beneden afgerond.

Vereenvoudigd: "gemakkelijk, rechtstreeks en permanent toegankelijk" (3:15d) is één feit; bij 3:15j horen eiser en boekhouding bij dezelfde nalatenschap, gemeenschap of vennootschap; wat een feit van 3:17 inhoudt voor 3:24 lid 2 en 3, geeft de
gebruiker op. Of een deel onverbrekelijk verband houdt (3:41), is één gegeven per deel; "voor zover" in 3:74 lid 1 geldt per handeling; "geheel of ten dele" (3:53 lid 2) staat alleen in de docstring; niet meedelen (3:51 lid 3) heeft geen gevolg voor het verweer. Hoger beroep en cassatie samen tellen bij 3:324 lid 2 als één geding. Of een opstal of erfpacht afhankelijk is verleend (3:7), vult de gebruiker in bij `overdraagbaarheid`; wat de houder toekomt (3:124) en het deel per verandering (3:123) zijn invoer. Bij verhaal heeft een vordering één grond voor voorrang. Bij 3:270 lid 2 is verondersteld dat de verkoper zijn verklaring geeft.

Het overgangsrecht (Overgangswet nieuw Burgerlijk Wetboek), ook dat bij 3:310 lid 5, is niet uitgewerkt, behalve art. 85a bij 3:83 lid 3. Voorrechten uit andere wetten, zoals dat van de fiscus, staan niet in de rangorde.

### Verwijzingen naar boeken die nog niet zijn uitgewerkt

Deze staan in de docstring bij het artikel en zijn te koppelen zodra het andere boek er is.

| Boek | Bepaling | Nodig voor |
|---|---|---|
| 2 | 2:1, 2:44a, 2:291a (staan in Lean, nog niet gekoppeld) | 3:305a, 3:305b |
| 2 | 2:309, 2:334a | 3:80 |
| 6 | 6:60 | 3:92 |
| 6 | 6:198, 6:212 | 3:120, 3:121 |
| 6 | 6:228–6:230 | 3:199 |
| 7 | de rest van titel 7 (opdracht) | 1:90 lid 3 (alleen 7:403 lid 2 is gekoppeld) |

### Nagekeken in Boek 3

Op 31 december 2026: elk van de ongeveer 650 leden, door een lezer die de regels niet schreef. De herstelde regels zijn daarna nog een tot vier keer door anderen gelezen. Bijna elke fout is hersteld met een stelling die haar vangt.

| Artikelen | Leden | Fout in de eerste lezing | Belangrijkste |
|---|---|---|---|
| 3:1–3:15j | 37 | 9 | huur van grond was een registergoed (3:10); twijfel sloot goede trouw altijd uit (3:11); de regels voor webwinkels golden voor iedereen (3:15d en 3:15e); een vennoot kon de privéboekhouding van een ander opeisen (3:15j) |
| 3:16–3:31 | 36 | 9 | de rang van twee inschrijvingen hing van de akte af, ook bij verenigbare rechten (3:21 lid 2); een bevel in hoger beroep redde de rang (3:20 lid 4); doorhalen kon zonder inschrijving van de verklaring of het vonnis (3:28 en 3:29) |
| 3:32–3:48, 3:57–3:59 | 45 | 12 | een grap waarvan de ander wist, bond toch (3:35); een ongevraagde bode bond de afzender (3:37 lid 4); de kring van een bestuurder werd vanaf de verkeerde kant gezien (3:46); een termijn van een dag was genoeg (3:57) |
| 3:49–3:56, 3:60–3:79 | 54 | 11 | een voorstel van de wederpartij redde ook een bedreiging (3:54); de termijn wachtte op ouders die niets meer te zeggen hadden (3:52); een gedeeltelijke bekrachtiging was niet te weigeren zonder termijn (3:69 lid 4) |
| 3:80–3:98 | 58 | 20 | een overdracht lukte ook bij een verboden cessie, een vernietigde koop of een onvervulde voorwaarde (3:84); de regels voor cultuurgoed keken niet naar de wegwijzersplicht (3:87); een stille cessie gaf goede trouw zonder mededeling (3:94) |
| 3:99–3:125 | 48 | 16 | wie het bezit kwijtraakte, verkreeg toch (3:99); de verhuurder die verkocht, maakte de huurder bezitter (3:111); kosten van na het inroepen telden niet (3:121 lid 3) |
| 3:166–3:200 | 79 | 15 | een van twee beheerders kon niet procederen (3:171); een afspraak bond ook wie niet meedeed (3:178); een deel bijleggen was genoeg (3:197); wie vergat iets te melden, verloor zijn aandeel (3:194) |
| 3:201–3:235 | 71 | 17 | wie mocht verhuren, mocht ook verkopen en stemmen (3:212); de duur ging verloren bij overdracht (3:223); schade telde ook als de vordering gedekt bleef (3:233) |
| 3:236–3:259 | 54 | 12 | elk beperkt recht op een vordering was stil te verpanden (3:239); een tweede pandhouder die verkocht, betaalde eerst de eerste (3:253); een aankondiging aan één belanghebbende was genoeg (3:249) |
| 3:260–3:275 | 54 | 14 | de vergoeding van de huurder kwam na alle hypotheken (3:264 lid 7); hypotheken vervielen zonder betaling (3:273); een bank kreeg verlof zonder te kijken naar wie voorging (3:264 lid 6) |
| 3:276–3:295 | 33 | 14 | elke voorrang had één vaste plaats, ook waar de wet per schuldeiser verschilt (3:284–3:292); een achterstelling gold tegenover iedereen (3:277) |
| 3:296–3:305e | 35 | 16 | een eis zonder belang werd toegewezen (3:303); de overlegtermijn was een dag te kort (3:305a en 6:240); elke gedragscode gold als verboden (3:305d) |
| 3:306–3:326 | 50 | 14 | een termijn die na 28 februari begon, kon een dag te vroeg eindigen; de dood van de dader werkte terug (3:310 lid 4); een lopend rechtsmiddel hield de verjaring van het vonnis niet tegen (3:324 lid 2) |

In Boek 3 kregen ook 135 leden of zinnen zonder regel er een, zoals 3:12, 3:18, 3:27 lid 1, 3:48, 3:66 lid 2 en 3:78. De volgende lezingen vonden nog ongeveer 65 fouten, waarvan een deel door het herstel zelf. Bij 3:80–3:125 waren vier of meer lezingen nodig, bij de andere delen twee of drie.

Breekproef met alle veranderingen die `tools/breek.py` kent:

| Bestand | Geprobeerd | Eerst gemist | Na nieuwe stellingen |
|---|---|---|---|
| `Zaken.lean` | 18 | 2 | 0 |
| `Goederen.lean` | 63 | 13 | 0 |
| `ElektronischVerkeer.lean` | 59 | 0 | 0 |
| `OpenbareRegisters.lean` | 141 | 17 | 3 |
| `Rechtshandelingen.lean` | 114 | 2 | 2 |
| `Handelingsbekwaamheid.lean` | 4 | 0 | 0 |
| `Pauliana.lean` | 67 | 1 | 0 |
| `Vernietiging.lean` | 57 | 2 | 0 |
| `Volmacht.lean` | 122 | 0 | 0 |
| `Verkrijging.lean` | 131 | 3 | 1 |
| `Derdenbescherming.lean` | 93 | 2 | 1 |
| `VerkrijgendeVerjaring.lean` | 49 | 11 | 1 |
| `Bezit.lean` | 61 | 0 | 0 |
| `Gemeenschap.lean` | 194 | 2 | 2 |
| `Verdeling.lean` | 33 | 0 | 0 |
| `Vruchtgebruik.lean` | 136 | 0 | 0 |
| `Zekerheid.lean` | 36 | 0 | 0 |
| `Pand.lean` | 161 | 5 | 4 |
| `Hypotheek.lean` | 263 | 1 | 1 |
| `Verhaal.lean` | 149 | 4 | 2 |
| `Rechtsvorderingen.lean` | 42 | 1 | 1 |
| `CollectieveActie.lean` | 118 | 2 | 2 |
| `Verjaring.lean` | 109 | 6 | 4 |
| `VerjaringStrafbaarFeit.lean` | 1 | 0 | 0 |

Wat overblijft, maakt geen verschil voor de uitkomst: een einddag die er altijd is, een geval dat de voorwaarde ernaast al uitsluit, het gewicht van een rang waarvan alleen de volgorde telt, en vaste waarden in een gedeelde regel die hier niet meetellen. In `Kinderalimentatie.lean` en `Evenredig.lean` valt niets te veranderen. Dat is een oordeel, geen bewijs.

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
bewaarderskeuze en inzage na beëindiging uit 2:24. De duur en de nietige benoeming van 2:19c lid 2 staan in Lean;
de overige leden van art. 106b–106d van de Faillissementswet zijn afhankelijkheden.
De gevolgen van de voorlopige voorzieningen uit 2:22 zijn gemodelleerd met de inschrijving en de kennis van de wederpartij.

[Vereniging.lean](Boek2/Vereniging.lean), [Verenigingsvergadering.lean](Boek2/Verenigingsvergadering.lean) en
[Verenigingsbestuur.lean](Boek2/Verenigingsbestuur.lean) modelleren de geldende artikelen van titel 2 over akte,
lidmaatschap, vergaderingen, bestuur, toezicht en jaarstukken.
Bij art. 2:49 lid 6 volgt de ontheffing van rechtswege uit [de samenhang met de Awb](Samenhang/Verenigingsontheffing.lean).

[`Samenhang/StatutenwijzigingBijOmzetting.lean`](Samenhang/StatutenwijzigingBijOmzetting.lean) rekent voor 2:18 lid 2 met de regels voor statutenwijziging van elke rechtsvorm.

Gekozen lezingen in titel 1 en 2:

- **"Na afloop van het boekjaar"** (onder meer 2:10, 2:49, 2:58, 2:101, 2:108, 2:394): de termijn begint op de dag na het boekjaar. Na een boekjaar tot en met 30 juni eindigen zes maanden op 31 december (`maandenNaAfloop`). Een termijn van hoogstens drie maanden wordt verlengd volgens de Algemene termijnenwet.
- **2:6 lid 2 en 2:130 lid 4**: de statuten kunnen de bevoegdheid van een ander dan een bestuurder ook met een bedragsgrens beperken. Alleen de rechtspersoon kan die inroepen.
- **2:13 lid 1**: een stem is een handeling die tot de rechtspersoon is gericht. De stem van een onbekwame is dus geldig, want zij zou vernietigbaar zijn (3:32 lid 2) en een stem kan niet worden vernietigd. Andere lezing: zij is ongericht en dan nietig.
- **2:16 lid 1**: herroeping door een lid of aandeelhouder gaat over een uitspraak die iedereen bindt, dus met de rechtspersoon als partij.
- **2:18 lid 5**: "van wie ten minste iemand" slaat op "anderen", niet op tegenstemmers.
- **2:19 lid 1 onder a**: "tenzij in de statuten anders is voorzien" hoort alleen bij de stichting.
- **2:19a lid 4**: zijn brief en publicatie allebei nodig, dan tellen de acht weken vanaf de laatste (andere lezing: een van beide is genoeg). "Voordien" is vóór de beschikking (andere lezing: binnen de acht weken). Een grond die pas na het voornemen opkomt, telt niet mee.
- **2:21 lid 2**: geslaagd herstel houdt alleen ontbinding volgens lid 1 tegen. Naar de letter geldt het ook voor lid 3.
- **2:24a lid 1 onder b en lid 4**: het is genoeg dat de rechtspersoon of een van zijn dochters lid of aandeelhouder is; dan tellen de stemmen en benoemingsrechten van hen allemaal. Pand alleen maakt niemand aandeelhouder. Andere lezing: met de stemrechten krijgt de pandhouder voor heel lid 1 de plaats van de aandeelhouder.
- **2:24a lid 3**: wie aandelen voor zijn rekening laat houden en over de rechten beslist of zich de aandelen kan verschaffen, geldt voor onder b als aandeelhouder.
- **2:35 lid 4**: de maand is alleen een uiterste grens: ook vóór ontvangst van het bericht, of na een bericht zonder redenen of niet op schrift, kan het lid in beroep. De schorsing eindigt met de beslissing op het beroep; letterlijk duurt zij in elk geval tot het einde van de beroepstermijn. Het lidmaatschap eindigt pas als de termijn zonder beroep voorbij is of het beroep is verworpen. Een langere termijn uit de statuten wordt niet verlengd door de Algemene termijnenwet.
- **2:36 lid 1 en 2**: wie tegen een latere dag opzegt, blijft tot die dag lid; het einde van elk later boekjaar is altijd toegelaten, ook bij strengere statuten.
- **2:37 lid 4 en 5**: een te hoog statutair quorum of een te hoge drempel telt als het hoogste toegelaten aantal, naar beneden afgerond. Andere lezing: de bepaling vervalt helemaal.
- **2:44 lid 2**: de grens voor registergoederen, borgtocht en dergelijke geldt voor ieder die de vereniging vertegenwoordigt.
- **2:44 lid 4, 2:47 lid 4, 2:129 lid 2 en 2:140 lid 4** (zo ook bij bv en stichting): "niet meer stemmen dan de andere tezamen" beperkt alleen meervoudig stemrecht. Een enige bestuurder of commissaris beslist met zijn ene stem; letterlijk zou hij nooit kunnen stemmen.
- **2:44 lid 6 en 2:47 lid 7**: een besluit schuift alleen door als het orgaan zonder het tegenstrijdige belang wel genoeg leden had.
- **2:47a lid 1**: ook een commissaris uit de akte van oprichting wordt geschorst en ontslagen volgens 2:37 lid 6.

### Coöperatie, onderlinge en wat de rechtsvormen delen

| Bestand | Artikelen | Onderwerp |
|---|---|---|
| [`Kapitaalvennootschap.lean`](Boek2/Kapitaalvennootschap.lean) | gedeeld | stemmingen (`Stemming`), beursnotering (`Notering`), vrij vermogen (`Vermogensstand`), termijnen |
| [`Bestuursverbod.lean`](Boek2/Bestuursverbod.lean) | 2:20a, 2:22a | wie na een verbod niet mag besturen; aandelen bevriezen |
| [`Bestuurstaken.lean`](Boek2/Bestuurstaken.lean) | 2:34a, 2:44a, 2:129a | uitvoerende en niet uitvoerende bestuurders |
| [`Toegangsvorm.lean`](Boek2/Toegangsvorm.lean) en [`DigitaleVergadering.lean`](Boek2/DigitaleVergadering.lean) | 2:53a lid 3, 2:117a, 2:117aa, 2:227a | vergaderen in een zaal, hybride of alleen digitaal: wie beslist, de eisen aan het middel, nood |
| [`Vergadering2026.lean`](Boek2/Vergadering2026.lean) | 2:38, 2:41, 2:113, 2:117a, 2:223, 2:227a (oud) | oproepen en op afstand vergaderen volgens het recht tot en met 2026, en het overgangsrecht |
| [`Cooperatie.lean`](Boek2/Cooperatie.lean) | 2:53a–2:63 | naam, tekort, jaarrekening, uittreden, onderlinge |
| [`Structuurregime.lean`](Boek2/Structuurregime.lean) | 2:63a–2:63c, 2:63e, 2:63h–2:63j; 2:152–2:154, 2:157, 2:160, 2:161, 2:164 | wanneer het structuurregime geldt en wat het vraagt |
| [`CooperatieToezicht.lean`](Boek2/CooperatieToezicht.lean) | 2:63d, 2:63f–2:63h, 2:63j, 2:63k | benoeming van commissarissen bij de grote coöperatie |

Art. 2:44a en 2:63k zijn nog niet in werking (Stb. 2020, 507); de regels zeggen dat zelf (`art2_44a_inwerking`). Het grensbedrag van 2:63b en 2:153 is invoer: het
koninklijk besluit staat niet in Lean en is niet gezocht.

Gekozen lezingen:

- **2:20a lid 1**: "ten minste drie jaar" is een minimum; de rechter kan langer opleggen. Het verbod loopt tot en met dezelfde datum drie jaar later.
- **2:55 lid 3 met 2:56 lid 1**: wat op een lid niet te verhalen is, gaat naar evenredigheid over de anderen, zo nodig in meer ronden. Wat iemand door het maximum in de statuten niet verschuldigd is, ontbreekt niet en schuift niet door; ook bij het doorschuiven betaalt niemand meer dan zijn maximum. Andere lezing: ook dat deel gaat naar wie zijn maximum nog niet heeft bereikt.
- **2:55 lid 1**: een langere statutaire termijn telt in maanden.
- **2:61 onder c en d**: de veertien dagen lopen volgens de Algemene termijnenwet. Veranderde de ledenlijst in het boekjaar niet, dan is er geen opgave nodig.
- **2:62 onder c**: "79-89" en "90-92" lopen tot en met art. 89 en 92 zelf, dus zonder 89a, 92a en 92b.
- **2:63a en 2:152**: aandelen die een ander voor iemands rekening houdt, tellen bij die laatste. Andere lezing: alleen wie zelf verschaft.
- **2:63b lid 2 onder b**: "krachtens wettelijke verplichting" is de plicht van art. 2 van de Wet op de ondernemingsraden, niet een cao-plicht of een vrijwillige raad, en de raad moet ook echt zijn ingesteld.
- **2:63d lid 2**: zonder het horen van de SER geldt de ontheffing als niet verleend. De tekst noemt geen gevolg.
- **2:63f lid 6 en 8**: een benoeming binnen de twee maanden is geldig, maar werkt pas als die zonder bezwaar van de ondernemingsraad voorbij zijn, of vanaf de dag waarop zijn bezwaar ongegrond is verklaard. De ondernemingskamer benoemt pas als de ondernemingsraad de benoeming niet meer kan tegenhouden. Andere lezing: de benoeming werkt meteen en vervalt bij bezwaar.
- **2:63g lid 2**: de benoeming werkt pas als twee maanden zonder bezwaar voorbij zijn, geteld vanaf een kennisgeving op of na de benoeming. Na bezwaar werkt zij vanaf de uitspraak, niet met terugwerkende kracht. Andere lezing: zij werkt meteen en vervalt bij bezwaar.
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

[`Samenhang/OndernemingsraadInVennootschap.lean`](Samenhang/OndernemingsraadInVennootschap.lean) verbindt het standpunt van de ondernemingsraad (2:107a, 2:134a) met de Wet op de ondernemingsraden,
[`Samenhang/InbrengZonderGoedkeuring.lean`](Samenhang/InbrengZonderGoedkeuring.lean) de vertegenwoordiging (2:130) met de goedkeuring van inbreng (2:94), en [`Samenhang/MededelingBijOmzetting.lean`](Samenhang/MededelingBijOmzetting.lean) de mededeling bij omzetting (2:71, 2:181) met de oproeping.
[`Scenarios/DirecteurMoetWeg.lean`](Scenarios/DirecteurMoetWeg.lean) volgt een belegger die de directeur van een beursfonds wil ontslaan.

Bedragen zijn hele eurocenten. De omrekenkoers van de gulden is invoer; de stellingen gebruiken 2,20371.

Gekozen lezingen:

- **2:67 lid 2**: "die dag" is de dag vóór de inwerkingtreding; bij ingang op 1 januari 2027 geldt de verhoging voor een bestaande nv vanaf 30 juni 2028.
- **2:67a lid 1**: omrekenen gaat naar de dichtstbijzijnde cent; een ronder bedrag mag ook, binnen vijftien procent.
- **2:67c lid 2**: "na 1 januari 2002" is vanaf 2 januari 2002.
- **2:71 lid 2**: het geldt ook bij omzetting in een stichting; een verzoek vóór de mededeling telt.
- **2:72 lid 1 en 2**: "binnen vijf maanden voor de omzetting" loopt tot en met dezelfde datum vijf maanden later.
- **2:72 lid 3**: een lid aan wie het besluit niet is meegedeeld, houdt de omzetting tegen.
- **2:74 lid 1**: de melding aan de Kamer van Koophandel geldt voor de gronden van lid 1, waarin de zin staat. Andere lezing: "een verzoek tot ontbinding" is ook dat van lid 2.
- **2:74 lid 3**: omzetting in een bv verhelpt alleen te weinig kapitaal, want de gronden van lid 1 gelden ook voor een bv (2:185). De tekst is ruimer: hij noemt de omzetting zonder onderscheid. Gaf de rechter geen termijn, dan telt elk herstel vóór de beslissing.
- **2:80 lid 2**: 94 procent van het nominale bedrag in geld is een minimum; zonder afgesproken uitstel is de hele prijs bij het nemen verschuldigd.
- **2:82 lid 4**: wie zijn bewijs op 1 januari 2020 zelf in bewaring gaf, houdt een toonderaandeel.
- **2:82 lid 5 en 6**: bewaring of inleveren uiterlijk op 31 december 2020 voorkomt het verlies van het aandeel; na bewaring in 2020 rusten de rechten tot het bewijs is ingeleverd. Andere lezing: na omzetting op naam helpt alleen inleveren.
- **2:82 lid 7**: weesaandelen tellen niet mee voor het tiende van 2:98a lid 3. Andere lezing: zij tellen mee, maar gaan zelf niet over.
- **2:82 lid 9**: de vennootschap kreeg de aandelen op 1 januari 2021, dus melden kon tot en met 1 januari 2026.
- **2:86a lid 1**: het aandeel gaat al over door de notariële akte; alleen de uitoefening van de rechten wacht op erkenning, betekening of inschrijving.
- **2:86 lid 1 en 2:86c**: voor de uitgifte van beursaandelen geldt geen vormeis; de vaste dagtekening van 2:86c lid 2 is alleen nodig voor erkenning, niet voor betekening.
- **2:86c lid 3 en 4**: vragen de statuten afgifte van het aandeelbewijs, dan geldt dat ook voor een stil pandrecht. Andere lezing: die eis vervalt samen met de erkenning.
- **2:87 lid 2**: een beslissing na afloop van de termijn telt niet; de goedkeuring geldt dan al als verleend. De termijn staat in de statuten, dus de Algemene termijnenwet verlengt haar niet.
- **2:87a en 2:87b lid 3**: een regeling zonder de deskundigenprijs telt niet als regeling waarmee gegadigden zijn gevonden.
- **2:90 lid 1**: wat op of vóór de dag van het ontslag is uitgeschreven, valt onder het ontslag.
- **2:92a, 2:201a, 2:359c en 2:359d lid 1**: aandelen waarvoor de wet geen stem toelaat, tellen aan geen van beide kanten mee (2:24d lid 1).
- **2:92a lid 3**: verstek voegt een ambtshalve onderzoek van lid 1 toe; de afwijzingsgronden van lid 4 blijven gelden.
- **2:92a lid 5, 2:201a lid 5 en 2:359c lid 6**: een uitkering of betaling gaat eerst van de gelopen rente af en dan van de prijs, zoals bij 6:44 lid 1. De gelopen rente komt pas na een jaar bij het bedrag waarover rente loopt (6:119 lid 2). Andere lezing: eerst van de prijs.
- **2:92a lid 5** (ook 6:119, 4:13 lid 4 en 4:84): elk rentejaar begint waar het vorige eindigde. Begint de rente op 29 februari, dan eindigt een gewoon jaar op 28 februari en loopt het jaar dat in een schrikkeljaar eindigt tot 29 februari.
- **2:92a lid 8**: bekendmaken is een plicht na het consigneren, geen voorwaarde voor de bevrijding. "Altijd" is vanaf de toewijzing met een vastgestelde prijs; gewijsde is niet nodig.
- **2:93 lid 2**: kan de nv niet bekrachtigen, omdat de handeling niet volgens 2:94 lid 1 in de akte staat, dan blijven de handelenden verbonden.
- **2:93 lid 3**: "binnen een jaar na de oprichting" loopt tot en met dezelfde datum een jaar later.
- **2:93 lid 3, slot**: de bestuurders zijn aansprakelijk naar 2:9, tegenover de vennootschap. Andere lezing: tegenover de derde, uit onrechtmatige daad.
- **2:93a, 2:94a, 2:94b, 2:204a en 2:204b**: "maanden voor" wordt teruggerekend, tot hooguit het eind van de maand. De peildag ligt bij de nv ook niet na de oprichting, omdat de beschrijving aan de akte wordt gehecht; bij de bv geldt alleen de ondergrens.
- **2:94 lid 2**: zonder goedkeuring is het bestuur onbevoegd; alleen de nv kan dat inroepen (2:130 lid 3).
- **2:94c lid 1 onder b**: op dezelfde datum twee jaar later zijn de twee jaren verstreken.
- **2:96 lid 1 en 2:98 lid 4**: een aanwijzing voor meer dan vijf jaar is er geen, want zij moet "voor een bepaalde duur van ten hoogste vijf jaren" zijn gegeven. Een te lange machtiging tot inkoop "geldt voor ten hoogste" vijf jaar of achttien maanden en werkt dus zo lang.
- **2:98 lid 1**: voor een nietige verkrijging van niet volgestorte aandelen noemt de wet geen aansprakelijkheid van de bestuurders.
- **2:94a lid 7**: de reserve blijft tot twee jaar na het tijdvak van lid 6 onder d, dus drie jaar na het deponeren. Betalingen gaan er ook in die tijd af.
- **2:98 lid 2 en 3**: bij een verkrijging om niet geldt de vermogenstoets niet, maar de eis van een tijdige jaarrekening en de grens van de helft wel. Het oudste boekjaar zonder vastgestelde jaarrekening beslist. Andere lezingen: alleen het laatste boekjaar telt; lid 3 geldt niet bij een verkrijging om niet.
- **2:98 lid 4 en 2:98d lid 1**: gaat een inkoop boven het maximum van de machtiging uit, dan is alleen het meerdere in strijd met de wet ("voor zover"). Andere lezing: de hele inkoop.
- **2:98 lid 8**: de eis van een tiende geldt ook na een verkrijging onder algemene titel; de wet noemt geen gevolg als het fonds eronder zakt.
- **2:98a lid 3**: na drie jaar gaat over wat er dan te veel is. Dochters en pand tellen mee voor de grens, maar er gaat nooit meer over dan de nv zelf houdt.
- **2:98a lid 5**: "van overeenkomstige toepassing op elk eigen aandeel … dat zij gedurende een jaar houdt": na een jaar gaan al deze aandelen over, ook onder een tiende.
- **2:98b**: aandelen op naam gaan alleen op de bestuurders over voor zover de nv ze zelf niet had mogen verkrijgen wegens 2:98 lid 2–4; de rest draagt de stroman over. Niet volgestorte aandelen blijven van hem. Andere lezing: aandelen op naam gaan altijd over.
- **2:98c lid 3**: eerdere leningen tellen mee door de reserve van lid 4, één keer.
- **2:98d lid 3**: hebben meer dochters te veel aandelen, dan zegt de wet niet hoe het teveel wordt verdeeld. De regel geeft per dochter een bovengrens.
- **2:105 lid 7**: een statutaire termijn van vijf jaar of korter verandert niets aan de verjaring van 3:308.
- **2:105 lid 8**: na een vastgestelde jaarrekening gaat alleen terug wat boven de vrije ruimte is betaald. Een tussentijdse uitkering die niet aan lid 4 voldoet, ook een vóór de vaststelling, gaat helemaal terug. Andere lezingen: altijd alles, of een uitkering vóór de vaststelling is alleen in strijd met lid 3 en hoeft niet terug.
- **2:110 lid 1**: de rechter kan machtigen zodra een gewone oproeping niet meer binnen de zes (of acht) weken past, of de vergadering later is gepland.
- **2:113 lid 3 en 5**: schrijven de statuten een brief voor, dan is de krant of de website niet genoeg. Bij een beursvennootschap is de aankondiging op internet er altijd; een brief uit de statuten komt daarnaast.
- **2:114b lid 5**: bij een bod mag de termijn eerder beginnen dan de dag na het uitbrengen; zonder uitgebracht bod en zonder gekozen begin loopt zij niet.
- **2:114b lid 6**: de uitzondering geldt niet voor een statutenwijziging of 2:161a. Andere lezing: opzeggen van het vertrouwen is een voorstel tot ontslag.
- **2:114a en 2:115**: terugtellen gaat in gewone dagen; de Algemene termijnenwet is niet toegepast.
- **2:115 lid 2**: de termijn van de rechter gaat ook bij een beursvennootschap voor; de sanctie van lid 1 geldt ook voor de 42 en de tien dagen.
- **2:118 lid 4**: een plafond is toelaatbaar als een groter bezit per gewone stem nooit meer krijgt dan een kleiner. Een staffel die naar beneden afrondt, kan daardoor afvallen.
- **2:118a lid 2**: zonder gemotiveerde mededeling werkt de weigering niet; een sanctie noemt het lid niet.
- **2:114 lid 1 onder c**: kun je zowel met een volmacht als elektronisch meedoen, dan noemt de oproeping beide procedures. Andere lezing: één is genoeg, want er staat "of".
- **2:116 en 2:226 lid 1**: een digitale vergadering die niet mag, geldt als een vergadering "elders dan behoort". Andere lezing: de besluiten zijn vernietigbaar of nietig (2:14 en 2:15), ook als iedereen er was.
- **2:38 lid 7, 2:117a lid 2, 2:117aa lid 4, 2:227a lid 2 en 5:127 lid 8**: wie geen stem heeft, hoeft met het middel niet te kunnen stemmen. De andere vier eisen gelden ook voor hem.
- **2:117aa lid 3**: een omstandigheid die buiten de statuten is bepaald en niet bij de oproeping voor de statutenwijziging stond, telt niet. Andere lezing: zij telt wel, maar dat besluit is aan te tasten.
- **2:117a lid 5, 2:117aa lid 7 en 2:227a lid 5**: een noodvergadering die niet als zodanig in de oproeping staat, mag niet digitaal. Andere lezing: dat is een gebrek in de oproeping.
- **Overgang naar 2027** (art. IV Stb. 2026, 161): een oproeping wordt beoordeeld naar het recht van de dag waarop zij is gedaan. Voor de e-mail bij de vereniging (2:41 lid 5) en de bv (2:223 lid 2) regelt lid 1 dat niet.
  "De wijze van oproeping" omvat ook wat de oproeping moet vermelden. Wie in 2027 voor het oude recht kiest (lid 4), roept ook volgens het oude recht op.
- **2:224 lid 1 en 2:227a lid 5**: ook de oproeping voor een noodvergadering van een bv zegt hoe je digitaal meedoet. Andere lezing: lid 5 noemt alleen lid 2 en 3.
- **2:119 lid 1**: een machtiging voor langer dan vijf jaar geldt de eerste vijf jaar. Andere lezing: zij is helemaal ongeldig.
- **2:120 lid 1**: zonder uitgebrachte stemmen is er geen staking, maar geen besluit.
- **2:120 lid 5**: onthoudingen zijn geen uitgebrachte stemmen.
- **2:123 lid 3**: een geweigerd gratis afschrift houdt het besluit niet tegen.
- **2:130 lid 3**: een grens die de wet niet toelaat, zoals een maximumbedrag, werkt naar buiten nooit, ook niet tegen wie haar kende.
- **2:132a en 2:142a**: groot is een nv na twee balansdata boven de grenzen en tot zij er twee achter elkaar onder zit. Zijn van een groep meer functies een voorzitterschap, dan telt de groep hooguit één keer dubbel.
- **2:134 lid 2**: de statuten mogen geen hogere drempel stellen dan 2:133 lid 2; de kapitaaleis is als "de helft" ingevuld. Een opkomsteis heeft geen eigen grens; andere lezing: niet hoger dan de helft.
- **2:135a lid 2**: schrijven de statuten een hogere meerderheid voor dan drie vierde, dan geldt die (2:120 lid 1). Andere lezing: 2:135a laat alleen een lagere toe. Bij een lagere blijft de volstrekte meerderheid nodig.
- **2:138 lid 2 met 2:394**: ook te laat publiceren na de vaststelling (2:394 lid 1) is een verzuim. Een tijdige publicatie van de nog niet vastgestelde jaarrekening telt voor de twaalf maanden van lid 3 (andere lezing: lid 3 vraagt de vastgestelde). Wie die jaarrekening niet onverwijld publiceert, is vanaf de eerste dag na de twee maanden in verzuim (andere lezing: enkele dagen later).
- **2:138 lid 6**: de drie jaar lopen vanaf dezelfde datum drie jaar eerder tot en met de dag vóór het faillissement. Een verzuim telt op de eerste dag na de termijn, en elke gemiste termijn apart. Andere lezing: wie niets herstelt, blijft elke dag in verzuim.
- **2:141 lid 2**: tussen twee schriftelijke berichten zit hooguit een jaar, en het eerste komt binnen een jaar nadat de raad er is. Andere lezing: één keer per kalender- of boekjaar.
- **2:142b lid 2**: of de raad evenwichtig is, wordt gemeten naar de zittende leden; "evenwichtiger" is een lid van het geslacht dat het minst voorkomt. Alleen een raad met één zetel is een raad van "één persoon".
- **2:145 lid 2**: de uitzondering voor beleggingsmaatschappijen met veranderlijk kapitaal geldt ook hier, via 2:135a lid 1. Andere lezing: het lid noemt haar niet.
- **2:153 lid 3 onder b**: een groep met precies evenveel werknemers binnen als buiten Nederland is niet vrijgesteld. Bij 2:155 lid 2 staat precies de helft van het totaal niet in de weg, maar elke buitenlandse moeder moet zelf een meerderheid buiten Nederland hebben (lid 1).
- **2:153 lid 3 en 2:154 lid 1 en 2**: een vrijstelling heft alleen de plicht tot opgaaf op. Het regime geldt zolang de opgaaf is ingeschreven en eindigt bij de doorhaling; de uitloop van drie jaar geldt alleen als is doorgehaald omdat 2:153 lid 2 niet meer is vervuld. Andere lezing: een vrijstelling beëindigt het regime meteen.
- **2:154 lid 4**: een voorstel is alleen nodig als het regime verplicht was, niet als het alleen vrijwillig in de statuten staat (2:157).
- **2:154 lid 5**: de ondernemingskamer kan de statuten vaststellen zodra de vergadering het voorstel heeft verworpen, of als twaalf maanden voorbij zijn. Een voorstel van vóór het besluit van lid 4 telt niet. Andere lezing: altijd pas na twaalf maanden.
- **2:158 lid 4 en 5**: een gebrek in de voorbereiding maakt de benoeming niet vanzelf ongedaan; het artikel noemt geen gevolg.
- **2:158 lid 6 en 7**: vier weken overleg moeten vol zijn voordat het verzoek wordt ingediend; de Algemene termijnenwet verlengt ze. Tot de ondernemingskamer beslist, hoeft de raad een kandidaat waartegen hij bezwaar maakte, niet voor te dragen.
- **2:161a lid 1 en 2**: zonder tijdige mededeling aan de ondernemingsraad, of van zijn standpunt aan de raad van commissarissen, is het besluit nietig tot die het bekrachtigt (2:14 lid 2); zonder redenen is het vernietigbaar. Andere lezing: elk gebrek houdt het ontslag tegen.
- **2:158 lid 9**: is de tweede vergadering bijeengeroepen, dan wacht de raad met benoemen. Andere lezing: hij kan meteen benoemen.
- **2:158 lid 10**: de overdracht eindigt op dezelfde datum twee jaar later; op die dag heeft de vergadering het recht weer zelf.
- **2:161 lid 2 en 3**: anders dan bij de coöperatie (2:63i) blijft een schorsing alleen in stand door een verzoek van de vennootschap zelf, hoeft de ondernemingsraad niet eerst te overleggen, en geldt 2:158 lid 10 mee.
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
- **2:175a lid 5 onder a**: naar de letter telt de dag van het onherroepelijke oordeel, niet die van het gedrag. Onder d telt het laatste eerdere faillissement.
- **2:175a lid 6**: alleen wie het buitenlandse verbod heeft gemeld, is uitgesloten, zoals er staat, en alleen als het ook binnen de drie jaar van lid 5 valt. Andere lezingen: ook wie het verzweeg; elke grond onder a tot en met e telt, wanneer ook.
- **2:181 lid 3**: wie na de omzetting in een nv nog om schadeloosstelling verzoekt, houdt zijn aandelen tot de dag van zijn verzoek.
- **2:187**: van de genoemde artikelen van titel 4 staan die een regel van titel 5 vervangen apart van die er alleen bij komen. Het artikel zelf maakt dat onderscheid niet.
- **2:192 lid 3 en 2:195 lid 4**: wie niet instemde met een afwijkende prijsregel, krijgt de prijs volgens deskundigen, als hij dat wil. Kopers die minder bieden, tellen niet als gegadigden (2:192 lid 4 en 2:192a lid 1).
- **2:192 lid 4**: na het verzoek vervalt de opschorting alleen als de aandeelhouder niet hoeft aan te bieden. Zou door de opschorting van het stemrecht niemand meer kunnen stemmen, dan vervalt de hele opschorting, ook die van uitkeringen. Andere lezing: alleen die van het stemrecht.
- **2:192 lid 4, 2:192a en 2:195 lid 1**: de drie maanden staan in de wet en zijn niet langer dan drie maanden, dus de Algemene termijnenwet verlengt ze. De zes maanden van 2:192a lopen vanaf de verlengde einddag. Bij de nv staat de termijn van 2:87 lid 3 in de statuten; die wordt niet verlengd.
- **2:195 lid 5**: het lid zet alleen bepalingen in de statuten opzij; het aanbieden van lid 1 blijft gelden, anders dan bij lid 6 en 7, die lid 1 wel noemen.
- **2:195**: het verbod van lid 3 en de beperking van lid 4 komen naast lid 1, tenzij de statuten ook dat uitsluiten.
- **2:195 lid 7**: "onderscheidenlijk": elk geval heeft zijn eigen verzoeker.
- **2:198 lid 3**: de statuten kunnen van beide eerste zinnen afwijken; bij 2:197 lid 3 alleen van de tweede.
- **2:206a lid 1**: "voor zover de statuten niet anders bepalen" geldt ook voor het voorkeursrecht zelf. Een eigen meerderheid in de statuten neemt de eis "telkens voor een enkele uitgifte" niet weg; daar moeten zij apart van afwijken.
- **2:206a lid 5 en 2:96a lid 5**: de Algemene termijnenwet verlengt de vier (nv: twee) weken als zij in een weekend of op een feestdag eindigen.
- **2:207 lid 3 en 2:216 lid 3**: betaalden de bestuurders maar een deel van het tekort, dan gaat de teruggave van de ontvanger eerst naar de vennootschap, tot haar tekort is gedekt. Andere lezing: meteen naar de bestuurders.
- **2:207a lid 1**: een verkrijging waarna de bv haar schulden niet kan betalen, is niet nietig: het artikel noemt alleen de reserves en de statuten. Andere lezing: wel, omdat 2:207 lid 2 haar verbiedt.
- **2:207d lid 1**: "slechts anders dan om niet … indien het bestuur … heeft ingestemd" is gelezen als: tegen betaling alleen met instemming, om niet altijd.
- **2:208 lid 6 en 2:216 lid 1**: gaat een uitkering, terugbetaling of ontheffing boven de vrije ruimte uit, dan is het hele besluit ongeldig. Andere lezing: alleen het meerdere ("voor zover").
- **2:208 lid 2**: een soort of uitgelote aandelen intrekken op grond van de statuten kan alleen als er echt iets wordt terugbetaald.
- **2:216 lid 2**: het bestuur moet weigeren als het de betalingsproblemen voorziet, en mag om geen andere reden weigeren.
- **2:224 lid 1**: plaats en tijd noemt het lid niet; de regel eist ze dus niet.
- **2:224 lid 3**: een mededeling kan ook alleen in het stuk op kantoor, als de oproeping ernaar verwijst, zoals bij de nv. Andere lezing van "alsmede": zij moet ook in de oproeping zelf.
- **2:225 en 2:224a**: terugtellen gaat in gewone dagen, zoals bij de nv. Bij een beursgenoteerde bv gelden de 42 dagen van 2:115 lid 2; wat er bij een te late oproeping gebeurt, blijft 2:225.
- **2:220 lid 1**: een kortere termijn uit de statuten wordt niet door de Algemene termijnenwet verlengd, de vier weken uit de wet wel.
- **2:227 lid 3 en 6**: wie geen vergaderrecht heeft omdat het is opgeschort, kan in de vergadering ook niet stemmen.
- **2:238 lid 2**: konden bestuurders en commissarissen niet adviseren, dan is het besluit genomen maar vernietigbaar (2:15 lid 1 onder a). Andere lezing: er is geen besluit.
- **2:244 lid 1**: een ander orgaan kan volgens de statuten ontslaan, maar niet schorsen.
- **2:253**: wat een soortvergadering benoemt, telt niet mee voor het derde deel dat "anderen" mogen benoemen.
- **2:267 lid 1**: verdwijnt de ondernemingsraad en komt er later een nieuwe, dan geldt de statutaire regeling weer. Andere lezing: zij is haar gelding voorgoed kwijt.
- **2:265a lid 2**: een echtgenoot of partner staat gelijk met een natuurlijke persoon; hebben zij samen alle aandelen, dan is daarnaast de regeling tot samenwerking van lid 1 nodig. Andere lezing: zij tellen samen als één persoon.
- **2:268 lid 4 en 5**: het standpunt van de ondernemingsraad hoeft niet te worden afgewacht; de zin daarover in 2:158 ontbreekt.
- **2:187 en 2:220 lid 1**: de machtiging bij een beursgenoteerde bv rekent met acht dagen oproepen. De 42 dagen van 2:115 lid 2 passen niet in de vier weken van 2:220.
- **2:224 lid 2 en 2:224a lid 1**: een onderwerp waarom houders tijdig verzochten, mag na de oproeping op dezelfde wijze worden aangekondigd, mits binnen de oproepingstermijn. Andere lezing: ook dan moeten alle vergadergerechtigden instemmen.
- **2:227b**: buiten de beurs telt een stem vooraf alleen als de stemmer bij de vergadering nog aandeelhouder is. Noemen de statuten een registratiedag, dan gaat die voor; de wet regelt dat voor de bv niet.
- **Zonder eigen regel**: dat de ondernemingskamer zo nodig "de gevolgen" regelt (2:264 lid 7, 2:271a lid 3), dat de minister aan een ontheffing voorschriften kan verbinden (2:266), en dat de ondernemingsraad zijn standpunt kan laten toelichten (2:271a lid 2).
- **2:249**: "voor zover deze bekend zijn gemaakt" slaat op de tussentijdse cijfers en het bestuursverslag. Andere lezing: ook op de jaarrekening.

### Stichting (titel 6)

[`Stichting.lean`](Boek2/Stichting.lean) bevat 2:285 lid 2 en 3 en 2:286–2:304, met de nog niet geldende 2:291a (Stb. 2020, 507; `art2_291a_inwerking`). Dat zwijgen op een verzoek om ontheffing een stichting wel en een bv niet helpt, staat in
[`Stichtingsontheffing.lean`](Samenhang/Stichtingsontheffing.lean).

Gekozen lezingen:

- **2:285 lid 1**: een notariële akte, een vermogen en een doel in de statuten zijn genoeg; ontbreekt iets anders van 2:286 lid 4, dan bestaat de stichting wel, maar kan de rechtbank haar ontbinden (2:21).
- **2:285 lid 3**: "ideële of sociale strekking" is een oordeel en dus invoer; aan oprichters en organen helpt het niet.
- **2:286 lid 2**: ook in een testament kunnen de statuten alleen Fries zijn bij een zetel in Fryslân ("ook dan").
- **2:287**: de zetel van de notaris geldt alleen als de statuten er geen noemen; dat 2:286 lid 4 er een eist, maakt het artikel niet zinloos.
- **2:290**: alleen uitkeringen van niet meer dan een kwart horen in het eigen register, zoals er staat.
- **2:292 lid 2**: een losse bestuurder zonder statutaire bevoegdheid bindt de stichting nooit; schijn van bevoegdheid (3:61) blijft buiten de regel.
- **2:296**: loopt er een geding over ontbinding op grond van 2:21 of 2:301 lid 1 onder a, dan kan de rechtbank ambtshalve wijzigen of vernietigen, ook als iemand dat vroeg die het zelf niet mag vragen.
- **2:295**: "te allen tijde": de termijn van een jaar van 2:15 lid 5 geldt niet.
- **2:297a lid 1**: de cijfers voor de grens worden als invoer gegeven, met de bedrijfsopbrengsten of baten die de stichting volgens bijzondere wetgeving in haar verantwoording opneemt, in plaats van de omzet. Dat 2:398 lid 5 geldt, is niet uitgewerkt.
- **2:300 lid 1**: een kleine stichting hoeft ook de overige gegevens niet toe te voegen, omdat 2:396 lid 7 ook 2:392 opzijzet. Andere lezing: het lid noemt 2:396 lid 7 alleen voor het bestuursverslag.
- **2:300a lid 2**: een gemiste publicatie geeft alleen een vermoeden als titel 9 voor de stichting geldt (2:360 lid 1 en 3); anders had zij uit 2:394 geen verplichting. Een verzuim van 2:10 telt bij elke stichting van lid 2.
- **2:301 lid 1**: het bestuur en de stichting zelf zijn als zodanig geen belanghebbende; een bestuurder kan dat voor zichzelf wel zijn.
- **2:298 lid 3**: het verbod loopt tot en met dezelfde datum vijf jaar later.

Verwijzingen binnen het BW naar artikelen die nog geen regel hebben, te koppelen zodra titel 8 en 9 en Boek 7 er zijn:

| Bepaling | Nodig voor |
|---|---|
| 2:383c–2:383e | 2:135, 2:135b |
| 2:398 lid 5 | 2:297a |
| 2:403, 2:415, 2:427 | 2:53a, 2:58, 2:101, 2:210, 2:245, 2:300 |
| 7:631 | 2:304 |
| 7:671b, 7:671c | 2:131, 2:241 |

De Wet giraal effectenverkeer (2:82) staat niet in Lean, evenmin als de richtlijnen 2006/43/EG en 2013/34/EU (2:94a), de verordeningen
(EG) 2157/2001 en 1435/2003 over de Europese vennootschap en coöperatie (2:153), (EU) 596/2014 over marktmisbruik en (EU) 1024/2013 over bankentoezicht (2:167 en 2:169) en de internationale
verslaggevingsstandaarden (2:167).

### Geschillenregeling (titel 8, afdeling 1)

[`Geschillenregeling.lean`](Boek2/Geschillenregeling.lean) werkt 2:336–2:343c uit; 2:342a is vervallen. De artikelen van het Wetboek van Burgerlijke Rechtsvordering staan als `vereist`.
2:351 en 2:352 (deskundigen) zijn gekoppeld in `Enquete.lean`, 7:904 (vernietiging van het deskundigenbericht) in 2:343c lid 4.

De lezingen staan in de kop van het bestand, met de andere lezing erbij. De belangrijkste:

- **2:336a lid 1 en 2:342 lid 1**: art. 2:24d telt statutair stemloze bv-aandelen mee voor de uitstoting, maar niet voor het stemrecht (`art2_336a_342_stemloos`).
- **2:339 lid 3**: "alsmede" geeft twee alternatieve gronden. De andere lezing: beide moeten gelden.
- **2:340 lid 1**: tegen de prijsbeschikking staat een hogere voorziening open; 2:341a lid 1 gaat daarvan uit.
- **2:341 lid 3 en 2:343a lid 3**: vallen aandelen terug onder lid 1, dan lopen de twee weken vanaf de dag dat dit vaststaat. De wet noemt geen begin.
- **2:343 lid 1, "voorzover"**: de vennootschap neemt het grootste aantal aandelen over dat 2:98 of 2:207 toelaat.

Open: 2:337 lid 1 en 2:340 lid 3 ("voorzover"): een afwijking of waardebeding telt geheel of niet, want de wet geeft geen maat voor een deel ervan.

Nagekeken op 31 december 2026: elk lid van 2:336–2:343c, door een lezer die de regels niet schreef, en de herstelde regels daarna door een tweede. 25 fouten hersteld, elk met een stelling:

- 2:336a: stemloze aandelen (lid 1), de beheerder mocht het voor al zijn aandelen vragen en lid 2 telde niet mee voor het derde deel (lid 1 en 2), de oproeping van art. 271 Rv is een brief en geen
  dagvaarding (lid 3), het nadeel van lid 5 gold ook voor 2:343 lid 5.
- 2:338 lid 2: na toewijzing hield het verbod van lid 1 ook de levering volgens de wet tegen.
- 2:340 lid 1 en 4: de prijs komt pas na het bericht; de veroordeling gold ook zonder toewijzing.
- 2:341 en 2:343a: leveren moest ook als de betekening niet werkte, als lid 2 voorging of zonder betaling (lid 1); elke belanghebbende telde als gelijkgestelde aandeelhouder (lid 1); het aanbod ging altijd
  volgens 2:195 (lid 2); schriftelijk aanvaarden ontbrak (lid 2); lid 3 gaf alles of niets terug; de verdeling over certificaathouders ontbrak (lid 6); de termijn van de overnemer (2:343a lid 1) en zijn
  gegevensplicht (2:343a lid 6) ontbraken.
- 2:342: de bv-pandhouder en de erfrechtelijke vruchtgebruiker (lid 1 en 3), het verbod om het beperkte recht over te dragen en de kortere voorlopige voorziening (lid 2).
- 2:343: van wie de gedragingen zijn (lid 1), "voorzover" (lid 1), de statutaire machtiging en reserve (lid 1), de uittreder die niets terugbetaalt (lid 1).
- 2:343b en 2:343c: 2:341a lid 2 gold niet mee; zwijgen telde als "geen verzet" (lid 1); de ondernemingskamer als vervanger van het bericht (lid 4) ontbrak.

Breekproef: 177 veranderingen, 170 gevangen, 2 ongeldig. De overige 5 veranderen de betekenis niet.

### Recht van enquête (titel 8, afdeling 2)

[`Enquete.lean`](Boek2/Enquete.lean) werkt 2:344–2:359 uit. Geen artikel is vervallen.

Gekoppeld:

- 2:344 onder b aan de WOR (`art2_344_wor`);
- de tijdelijke aanstelling (2:349a lid 2, 2:356 onder c) aan 2:132a, 2:138, 2:142a, 2:142b en 2:248;
- de bevoegdheden van de onderzoekers (2:351, 2:352) aan de deskundigen van 2:71, 2:92a, 2:201a, 2:339, 2:343, 2:343c, 2:359c en 2:359d, en de eerste drie zinnen van 2:350 lid 3 aan die van de uitkoop;
- het verweerschrift en de verschijning (2:349a lid 1) aan 2:114b lid 4 en 2:355 lid 3;
- de termijn van 2:355 lid 2 aan de Algemene termijnenwet.

De lezingen staan in de kop van het bestand. De belangrijkste:

- **2:346 lid 1 onder b**: "een bedrag van aandelen ... tot een nominale waarde van € 225 000" is een bedrag ter grootte van € 225 000, dus een ondergrens. Dat is de gewone betekenis van de hele zin: "of zoveel
  minder als de statuten bepalen" verlaagt de drempel, en als plafond zou ieder met één aandeel bevoegd zijn (`art2_346_ondergrens`).
- **2:346 lid 1 onder d**: op de beurs telt alleen de honderdste of de slotkoers van € 20 miljoen, ook bij een klein kapitaal.
- **2:349 lid 1**: de raad hoort het voornemen; het bestuur en de ondernemingsraad horen het indienen.
- **2:349a lid 2**: wat definitief is (vernietiging, ontslag, ontbinding), kan niet als onmiddellijke voorziening.
- **2:351 lid 2**: de inlichtingenplicht bij een nauw verbonden rechtspersoon geldt pas na machtiging.

Zonder regel, omdat de zin de rechter alleen ruimte of tempo geeft: 2:349a lid 1 (spoed, ambtshalve horen), 2:349a lid 3 (redelijke termijn), 2:350 lid 4 (anderen horen), 2:352 lid 2 (bijstand van de openbare
macht) en 2:357 lid 2 (gevolgen regelen). Verordening (EU) 1024/2013 (toezicht van de ECB, 2:348) staat niet in Lean.

Nagekeken op 31 december 2026: elk lid van 2:344–2:359, door een lezer die de regels niet schreef, en de herstelde regels daarna door een tweede. 16 foute regels hersteld, elk met een stelling: 2:345 lid 1
(schriftelijk, en de losse invoer voor bevoegd en ontvankelijk), 2:346 lid 1 (elk onderdeel gold voor elke rechtsvorm; de statutaire drempel was geen getal) en lid 2 (de niet uitvoerende bestuurders, alleen bij nv
en bv), 2:348 (meer dan één toezichthouder), 2:349 lid 1 (kennisgeving) en lid 2 (geen ondernemingsraad), 2:349a lid 2 (de afweging en de definitieve voorzieningen), 2:351 lid 1 (wat de onderzoekers zelf nodig
achten; bezittingen) en lid 2, 2:352 lid 1 (op verzoek), 2:353 lid 2 (de advocaten), 2:355 lid 2 (de dag van nederlegging) en lid 4 (gelegenheid is genoeg), 2:356 (een schorsing wiste een eerdere aanstelling) en
2:359 lid 1 (wie is verschenen, kon niet in cassatie). Daarnaast hebben 15 zinnen die open stonden nu een regel: 2:345 lid 1 (cv en vof) en lid 2 (inlichtingen), 2:349 lid 2 (mededeling), 2:350 lid 2 (woonplaats),
lid 3 (vergoeding, kosten, geschil, zekerheid) en lid 4 (benoeming), 2:352 lid 2 (last), 2:352a (bij het verhoor), 2:353 lid 1, 2 en 4, en 2:357 lid 1.

Breekproef: 198 veranderingen, alle gevangen.

### Het openbaar bod (titel 8, afdeling 3)

[`OpenbaarBod.lean`](Boek2/OpenbaarBod.lean) werkt 2:359a–2:359d uit. Gekoppeld: de bedenktijd (2:114b), de groep (2:24b), de uitkoop (2:92a), de deskundigen (2:350–2:352) en de Algemene termijnenwet. De lezingen
staan in de kop van het bestand. De belangrijkste:

- **2:114b lid 1**: de uitzondering voor wie gebruik maakt van 2:359b lid 1 onder a geldt voor de vennootschap, dus bij elke notering.
- **2:359b lid 1 en 2**: de oproep van 42 dagen is een voorwaarde voor de goedkeuring.
- **2:359c lid 6**: een uitkering gaat eerst van de gelopen rente af en dan van de prijs, met dezelfde regel als 2:92a lid 5 (`art2_92a_prijs`).

Open: "op korte termijn" (2:359b lid 2) en de hoogte van de vergoeding of prijs (2:359b lid 3, 2:359c lid 6) zijn open normen. Geen regel van 2:359b–2:359d vraagt zelf of de vennootschap onder 2:359a valt.
Richtlijn 2004/25/EG (2:359b lid 4) staat niet in Lean.

Nagekeken op 31 december 2026: elk lid van 2:359a–2:359d, door een lezer die de regels niet schreef, en de herstelde regels daarna door een tweede. 8 foute regels hersteld, elk met een stelling: 2:359b lid 2 (één stem
gold bij elk besluit; het einde van de aanvaarding ontbrak), 2:359b lid 4 (het besluit had geen gevolg voor lid 1 en 2), 2:359c lid 1 en 2:359d lid 1 (een buitenstaander en maatschappijen uit verschillende groepen
telden mee; "voor eigen rekening", "tegen de gezamenlijke andere aandeelhouders" en "aan de bieder" ontbraken), 2:359c lid 2 (de drempel was een Bool), 2:359c lid 6 (uitkeringen buiten het tijdvak gingen ook van de
prijs af, en er was er maar één), 2:359c lid 8 (alleen houders met een bekend adres), 2:359c lid 9 (de melding van bekende lasten) en 2:359d lid 7 (het grootste deel van 2:359c gold niet mee). Nieuw zijn de regels
voor 2:359c lid 6, eerste en vijfde zin, en lid 9, laatste zin.

Breekproef: 114 veranderingen, 113 gevangen, 1 ongeldig.

### Nagekeken: titel 5 en 6

Op 31 december 2026: elk lid van de geldende artikelen van 2:175 tot en met 2:304 (ongeveer 430 leden), door een lezer die de regels niet schreef. De herstelde regels zijn daarna door een ander gelezen; dat gaf nog 29 fouten, vooral in regels die net waren hersteld.
Elke fout is hersteld, vrijwel altijd met een stelling die haar vangt. Een deel zat in regels die de bv met de nv deelt en is dus ook daar hersteld.

| Artikelen | Fout in de eerste lezing | Belangrijkste |
|---|---|---|
| 2:175–2:186, 2:189, 2:189a | 11 | ook wie geen buitenlands bestuursverbod heeft, moet dat verklaren (2:175a lid 5); werkdagen eindigden op zondag (2:175a lid 3); een Amerikaan kon elektronisch oprichten (2:176); verzet te laat of zonder waarborg telde (2:182 lid 3) |
| 2:190–2:194, 2:196–2:196c, 2:199, 2:201, 2:202 | 9 | de Algemene termijnenwet verlengt de drie maanden van 2:192 lid 4 en 2:192a; opschorten per recht (2:192 lid 4); 2:202 vraagt, anders dan 2:92b, dat het certificaat in strijd met het verbod is uitgegeven |
| 2:203–2:216 | 15 | bij 2:208 gold een verbod om de statuten te wijzigen niet, en kwam er ontheffing uit een besluit dat alleen terugbetaalde; een fusie of een geschenk gaf een tekort dat bestuurders moesten vergoeden (2:207 lid 5); de rechtsgevolgen van 2:207a en 2:207d ontbraken; dividend in aandelen (2:216 lid 11) |
| 2:187, 2:217–2:238 | 9 | een wijziging naar een vergaderplaats in Antwerpen of ander stemrecht kon met een gewone meerderheid (2:231 lid 4); instemmen met de plaats herstelde ook een te late oproeping (2:226 lid 3); besluiten buiten vergadering telden niet voor 2:222; leesvervanging van 2:187 |
| 2:239–2:260 | 8 | onder het structuurregime benoemde de raad zichzelf (2:252); elke soort aandelen telde als dezelfde soort (2:242, 2:244, 2:257); het bestuur kon zichzelf aanwijzingen geven (2:239) |
| 2:262–2:276 | 8 | een bezwaar waarover nog niet was beslist, dwong de raad toch tot voordragen (2:268 lid 6 en 7, ook 2:158); aftreden voor het regime gold (2:271 lid 1); drempel bij een beursgenoteerde bv (2:264 lid 6) |
| 2:285–2:304 | 15 | een stichting zonder zetel in de statuten bestond niet (2:285 lid 1); een bestuurder was geschorst zonder besluit (2:292a lid 3); een bevel zonder verzoek (2:297 lid 2); 2:303 vroeg een inschrijving; vermoeden zonder publicatieplicht (2:300a lid 2) |
| 2:195, 2:197, 2:198, 2:201a en 2:92a lid 5 en 7 | 10 | na een aanbod mocht iedereen kopen, en een verlopen verkoopverbod nam ook de aanbiedplicht weg (2:195); een latere afspraak over het stemrecht sloeg goedkeuring over (2:197 en 2:198 lid 3); een stille pandhouder stemde (2:198 lid 5) |

Breekproef op dezelfde dag, met alle veranderingen die `tools/breek.py` kent, in een aparte werkmap:

| Deel | Geprobeerd | Eerst onopgemerkt | Daarna gevangen met een stelling | Maakt geen verschil | Ongeldig |
|---|---|---|---|---|---|
| Bv en stichting (8 bestanden) | 779 | 14 | 3 | 11 | 0 |
| Gedeelde regels die zijn gewijzigd (9 bestanden) | 1234 | 25 | 1 | 24 | 5 |

Nog open, als twijfel van een lezer: een voorzitter van een ander statutair toezichtorgaan (2:242a lid 1 onder b), functies in de eigen groep (2:252a lid 2 onder b), de vrijstelling van het bestuursverslag bij het verzuim van 2:248 lid 2,
de grond voor matiging (2:248 lid 4), het verband tussen misleiding en schade (2:249), stemrechtloze aandelen in de telling van 2:220, 2:224a en 2:265a, en de centrale ondernemingsraad bij 2:268 lid 11.

### Nagekeken: titel 1 tot en met 4

Op 31 december 2026: elk lid van de 230 geldende artikelen van 2:1 tot 2:175 (ongeveer 811 leden), door een lezer die de regels niet schreef. Daarna zijn de herstelde regels nog een of twee keer door een ander gelezen.

| Artikelen | Fout in de eerste lezing | Belangrijkste |
|---|---|---|
| 2:1–2:16, 2:20, 2:20a, 2:22a, 2:26, 2:53, 2:64 | 13 | termijnen "na afloop van het boekjaar" eindigden een dag te vroeg (2:10 en verder); de schorsing van een bevel had geen gevolg (2:22a lid 4); 2:16 lid 2 beschermde ook derden niet |
| 2:17–2:25 | 12 | toerekening van stemmen telde niet mee (2:24a lid 3 en 4); herstel hield ontbinding door de Kamer niet tegen (2:19a lid 4); overschot buiten geld (2:23b lid 3) |
| 2:27–2:52 | 22 | opzeggen tegen een latere dag (2:36); een te hoog quorum blokkeerde de vergadering (2:37 lid 4); een enige commissaris kon niet stemmen (2:47 lid 4) |
| 2:53a–2:63k | 20 | wie al lang geen lid was, droeg bij (2:55); overige gegevens die zich niet voordoen (2:58); wanneer de ondernemingskamer benoemt (2:63f) |
| 2:65–2:86c, 2:90–2:92, 2:92b | 16 | bewaring gaf de rechten terug (2:82 lid 5); uitgifte vroeg een leveringsakte (2:86) |
| 2:87–2:89a, 2:92a–2:94c | 22 | 2:92a lid 3 (verstek liet lid 4 vallen, ook in 2:201a), lid 5 (uitkeringen buiten het tijdvak) en lid 8 (bekendmaken); een pandhouder stemde zonder goedkeuring (2:89 lid 3) |
| 2:95–2:105 | 20 | een opgebruikte machtiging bleef gelden (2:98 lid 4); uitkeren vóór de vaststelling hoefde niet terug (2:105 lid 8) |
| 2:107–2:128 | 20 | statutaire registratiedag (2:119 lid 4); gronden en einde van de bedenktijd (2:114b); noodemissie (2:115) |
| 2:129–2:139, 2:142a, 2:145, 2:150 | 14 | verzuim van balans, bewaren en acht dagen telde niet, en verzuim van langer dan drie jaar geleden wel (2:138); hogere statutaire meerderheid (2:135a) |
| 2:140–2:149, 2:152–2:170 | 17 | de raad benoemde commissarissen zelf (2:159); wanneer het regime en de keuze van 2:154 en 2:155 gelden |

De volgende lezingen vonden nog ongeveer vijftig fouten, vooral in de regels die net waren hersteld. Elke fout is hersteld, vrijwel altijd met een stelling die haar vangt.

Breekproef op dezelfde dag, op 37 bestanden, met alle veranderingen die `tools/breek.py` kent, in een aparte werkmap waar niets anders bouwde:

| Deel | Geprobeerd | Eerst onopgemerkt | Daarna gevangen met een stelling | Maakt geen verschil | Ongeldig |
|---|---|---|---|---|---|
| Titel 1 en gedeelde regels | 849 | 41 | 30 | 11 | 0 |
| Titel 2 en 3 | 794 | 25 | 0 | 25 | 2 |
| Titel 4 | 1959 | 31 | 2 | 29 | 5 |
| Bv en stichting, vier gewijzigde bestanden | 259 | 1 | 0 | 1 | 0 |

"Maakt geen verschil" is een oordeel, geen bewijs. Het gaat vooral om een vaste waarde voor een deel van een gedeelde regel dat hier niet wordt gebruikt, om een termijn die altijd een einddag heeft, en om de eerste dag
van artikelen die nog niet in werking zijn.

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
[`Samenhang/ErfrechtEnGemeenschap.lean`](Samenhang/ErfrechtEnGemeenschap.lean) verbindt Boek 4 met art. 1:12, 1:94, 1:104, 1:133, 3:168, 3:219 en 3:221, art. 1:90 lid 3 met de opdracht (7:403) en 1:99 met 1:120, en
[`Samenhang/BewindInHandelsregister.lean`](Samenhang/BewindInHandelsregister.lean) met de Handelsregisterwet 2007.
[`Scenarios/OnterfdeDochter.lean`](Scenarios/OnterfdeDochter.lean) volgt een onterfd kind naast een weduwe.

Bedragen zijn hele getallen en worden bij delen naar beneden afgerond. Redelijkheid, billijkheid, gewichtige redenen, behoefte en de bedoeling van
de erflater zijn invoer. Rechtspraak over Boek 4 is niet geraadpleegd.

### Gekozen lezingen in Boek 4

- **Termijnen**: op een termijn van hoogstens drie maanden past de Algemene termijnenwet (art. 4 van die wet), op een langere niet. "Niet opeisbaar voordat zes maanden zijn verstreken" is opeisbaar vanaf de dag erna.
- **4:7 lid 2**: legaten en giften die als legaat gelden staan niet in de rangorde en komen achteraan (4:120 lid 1), in de omgekeerde volgorde van de vermindering (4:120 lid 3 en 4:126 lid 1). Voorrang uit Boek 3 werkt binnen de rang van 4:7 (`Voorrangsschuld`), maar een afgesproken achterstelling (3:277 lid 2) gaat voor die rang, bij achterstelling bij allen ook tegenover legaten; de opbrengst van een verpand of verhypothekeerd goed is niet van de rest gescheiden.
- **4:12**: binnen een staak zijn halfbroers niet onderscheiden, omdat 4:11 lid 2 naar de band met de erflater kijkt.
- **4:18 lid 2**: betalingen van voor de ongedaanmaking worden naar erfdeel verrekend; de wet noemt geen maatstaf.
- **4:23 lid 3**: ook de vordering na een vervreemding is na een schuldsanering weer niet opeisbaar, al noemt 4:23 lid 5 van 4:13 niet.
- **4:24 lid 2**: wat in de plaats kwam van een goed van de kant van de stiefouder is niet uitgezonderd, want lid 2 verwijst alleen naar lid 1, eerste zin.
- **4:26 lid 2**: bij insolventie rust "de verplichting" van lid 1, dus melden en goedkeuring vragen, op de curator of bewindvoerder.
- **4:27**: met alleen stiefkinderen, en zonder eigen kinderen, kan de wettelijke verdeling ook werken (`art4_27_alleenStiefkinderen`).
- **4:30 lid 5**: een aanwijzing van de erflater gaat ook voor de tweede zin, over een natuurlijke verbintenis.
- **4:31 lid 1**: "niet met vruchtgebruik belaste goederen": "niet" hoort bij "belaste". Andere lezing: `art4_31_niet`.
- **4:45 lid 2**: een vervreemdingsverbod vervalt zonder de beschikking mee te nemen, ook als het de beslissende beweegreden was; de nietigheid staat alleen in lid 1.
- **4:67 onder c**: een huis tegen een woonrecht voor het leven en een toezegging die bij het overlijden nog openstond, gelden als voordeel dat pas daarna ten volle wordt genoten.
- **4:75**: een voorwaarde of last naast een bewind op vermelde grond maakt verwerpen niet vrij (lid 1); de rechter kan te zware regels ook na de drie maanden wijzigen (lid 2, tweede zin).
- **4:81 en 4:83**: de zes maanden gelden naast elk uitstel, behalve bij de wettelijke verdeling; bij een omstandigheid van 4:83 is de vordering ook na het overlijden van de echtgenoot opeisbaar.
- **4:82**: het uitstel tot het overlijden gaat ook bij insolventie van de langstlevende door. Andere lezing: 4:81 lid 2 geldt daarnaast.
- **4:89 lid 3**: giften van dezelfde dag worden naar evenredigheid ingekort; geen van beide is jonger.
- **4:95 lid 1**: een onderhandse wil van wie niet kon lezen is nietig ("kan niet geldig worden gemaakt"). Andere lezing: vernietigbaar (4:109 lid 4).
- **4:97**: een getypt briefje is geen codicil en dus nietig (4:94); een geschreven en ondertekend briefje zonder datum is vernietigbaar (4:109 lid 4).
- **4:104**: ook in nood geldt wat 4:95 lid 1 en 2 over lezen en waarmerken zegt.
- **4:125 lid 1**: een geldlegaat is opeisbaar op de dag nadat zes maanden om zijn, zoals de legitieme. Andere lezing: op de laatste dag zelf.
- **4:140 lid 1**: de dertig jaar zijn bereikt op de dertigste verjaardag van de sterfdag.
- **4:142 lid 3 en 4:158 lid 2**: zijn beheerders het oneens, dan wachten zij de kantonrechter af, ook als die nog niet is gevraagd.
- **4:149 lid 2, 4:164 lid 2 en 4:206 lid 5**: een schorsing vervalt bij afwijzing van het ontslag, maar duurt bij ontslag voort tot het ontslag ingaat.
- **4:152**: de echtgenoot met vruchtgebruik kan het beheer van de executeur zelfstandig beëindigen; de erfgenamen alleen samen.
- **4:159 lid 2**: ontbreekt een verdeling in de uiterste wil, dan gaat wat de kantonrechter over de verdeling van het loon bepaalt voor wat de bewindvoerders afspreken.
- **4:167**: een bewind dat alleen in een gemeenschappelijk belang is ingesteld, valt onder lid 2; lid 3 geldt pas als het ook voor de rechthebbende zelf is.
- **4:179 en 4:180 lid 2**: ook bij opzegging geldt "voor zover": alleen het belang waarvoor die opzegging er is, valt weg.
- **4:184**: verhaal op een beneficiaire erfgenaam (lid 3) gaat niet verder dan het deel waarvoor hij verbonden is; 4:14 lid 3 beschermt een kind niet dat voldoening verhindert, goederen wegmaakt of als vereffenaar ernstig tekortschiet (b, c en d). Tijdens de vereffening is ook op de vordering van een beneficiair kind op de echtgenoot geen verhaal mogelijk (4:223 lid 1).
- **4:192 lid 4**: aanvaardt een mede-erfgenaam beneficiair voordat de gestelde termijn afloopt, dan geldt wie blijft zwijgen als beneficiair en niet als zuiver aanvaardend.
- **4:200 lid 1**: wie alleen voor een uitgestelde legitieme met zijn hele vermogen instaat (4:87 lid 5), houdt de bescherming tegen vermenging.
- **4:206 lid 6**: alleen de benoeming komt in de Staatscourant, het einde van de hoedanigheid alleen in het boedelregister.
- **4:209 lid 1**: is er een rechter-commissaris, dan komt zijn voordracht in de plaats van een verzoek.
- **4:220 lid 1**: de zes maanden voor consignatie lopen vanaf de dag waarop de uitdelingslijst verbindend werd; de wet noemt geen begin.
- **4:220 lid 3**: een legataris kan goederen aanwijzen, ook tegenover wie wel op de lijst stond maar niet is voldaan.
- **4:226 lid 1**: na een wettelijke verdeling telt alleen of de echtgenoot de goederen wil; weigert die, dan gaan zij naar de Staat, ook als een kind bereid is.
- **4:233 lid 2**: wie meer kreeg dan zijn aandeel, valt uit de verdeling weg; de anderen delen de boedel met alleen hun eigen inbreng.

### Wat bij Boek 4 nog ontbreekt

De Faillissementswet, de Auteurswet, de Wet op de naburige rechten, het Besluit boedelregister, de twee besluiten over noodtestamenten (4:100 en 4:102) en de Erfrechtverordening (EU) 650/2012 staan nog niet in Lean, evenmin als art. 673–679 en
87 Rv. De Faillissementswet weegt het zwaarst: de vereffening leent er de verrekening, de positie van pand- en hypotheekhouders, de verzekeringen en de uitdelingslijst van.
Het overgangsrecht is niet uitgewerkt.

### Nagekeken in Boek 4

Op 31 december 2026: elk lid, door een lezer die de regels niet schreef. De herstelde regels zijn daarna door een ander gelezen. Bijna elke fout is hersteld met een stelling die haar vangt.

| Artikelen | Fout in de eerste lezing | Belangrijkste |
|---|---|---|
| 4:1–4:12, 4:115, 4:117, 4:130 | 23 | een kind dat verwierp hield de ouders tegen (4:10); wie voor de erflater stierf "bestond" (4:9); een staak voorbij de zesde graad telde (4:12 lid 3); legaat en onherroepelijke gift deelden gelijk (4:7) |
| 4:13–4:27 | 36 | de piano van stiefmoeder was via 4:20 op te eisen (4:24); een derde die op de laatste dag kocht, was niet beschermd (4:18 lid 2); de vorm van de beschrijving (4:16 lid 2); een deel van de vordering overdragen (4:25 lid 5) |
| 4:28–4:41 | 27 | huurwoning en inboedel (4:28); behoefte was alles of niets (4:33 lid 2); 4:32 had geen gevolg; de verlengde verjaring kon korter worden (4:37 lid 3) |
| 4:42–4:62 | 24 | dwaling zonder vermelding maakte vernietigbaar (4:43 lid 2); een scheiding van voor het testament liet het vervallen (4:52); ongeboren verkrijgers kregen altijd iets (4:56); de notaris bij een gesloten envelop (4:61) |
| 4:63–4:78 | 18 | een niet te betalen toezegging verlaagde de legitieme (4:66 lid 2); geld ineens zonder op tijd te vragen (4:74 en 4:75); 4:74 lid 3 had geen gevolg |
| 4:34, 4:79–4:92 | 32 | een legaat aan een ander wachtte op het overlijden (4:81 lid 2); een clausule voor wie geen contract had werkte (4:82); beide legitimarissen kregen geen gelijk deel (4:87 lid 3); de polis en het gedeeltelijk uitsluiten (4:91); 4:90 lid 2 gold ook voor de weduwe (4:34) |
| 4:93–4:114 | 20 | een plaatsvervanger aan boord was altijd bevoegd (4:101); een briefje zonder datum was nietig (4:97); de onderhandse noodwil kende geen getuigen, omstandigheden of vernietigbaarheid (4:104, 4:105 en 4:108) |
| 4:118–4:141 | 30 | een legaat kwam uit de hele nalatenschap in plaats van uit het erfdeel van de belaste (4:120 lid 2); geldlegaten gaven vruchten (4:124); verzuim (4:125 lid 3); een voorwaardelijk geldlegaat verviel na dertig jaar (4:140 lid 2) |
| 4:116, 4:142–4:152, 4:182–4:189 | ongeveer 45 | wie zuiver aanvaardde, stond voor de hele schuld in en niet voor zijn deel, en een kind bij de wettelijke verdeling was niet beschermd (4:184 lid 2 met 4:14 lid 3); verkopen kon zonder overleg (4:147 lid 2); schorsing had geen gevolg (4:149 lid 2); de rekening als niet zeker is wie erft (4:151) |
| 4:153–4:181 | ongeveer 40 | de rechter kon het loon altijd aanpassen, en bewindvoerders konden geen andere verdeling afspreken (4:159 lid 2 en 3); een mondeling besluit hief het bewind op (4:179 lid 1) |
| 4:190–4:201, 4:227–4:233 | ongeveer 35 | naast een benoemde vereffenaar bleven de erfgenamen vereffenaar (4:195); een verlenging kon de termijn korter maken (4:193); aan wie een toegerekende schuld ten goede komt en voor welk bedrag (4:228); inbreng tot een bepaald bedrag (4:229 lid 1) |
| 4:202–4:226 | ongeveer 64 | een kind dat de spullen niet wilde, liet ze bij de Staat belanden terwijl moeder alles al had (4:226 lid 1); elke last telde als legaat (4:211 lid 1); een te late schuldeiser kon erfgenamen niet aanspreken (4:220 lid 2); de uitdelingslijst nam een uitgestelde legitieme mee (4:218 lid 4) |
| 5:91 lid 3 | 1 | het beding werkte ook tegenover de erfpachter en zijn erfgenaam niet als het niet in de splitsingsakte stond |

De tweede lezing van 4:1 tot en met 4:141 vond nog dertien fouten, die van 4:142 tot en met 4:233 ongeveer dertig en een derde en vierde lezing van de laatste wijzigingen nog zes, veel ervan ontstaan door het herstel; ook die zijn hersteld.

### Breekproef op Boek 4

Op 31 december 2026 is in elke rekenregel van Boek 4, en in de drie bestanden daarbuiten die eraan vastzitten, elk getal, elke vergelijking, elke ontkenning, elke en/of en elk minimum of maximum een voor een veranderd, met een script en zonder steekproef.
"Eerst gemist" komt uit een eerdere ronde, toen de regels en dus de aantallen nog iets anders waren (–: toen niet of niet helemaal getest). "Gemist op de eindstand" is geteld na het laatste herstel van de regels, "na nieuwe stellingen" nadat er nog 22 stellingen bij kwamen.
Constructoren, standaardwaarden, docstrings en de keuze van invoer raakt de proef niet.

| Bestand | Veranderingen | Eerst gemist | Gemist op de eindstand | Na nieuwe stellingen |
|---|---|---|---|---|
| `Aanvaarding.lean` | 114 | – | 10 | 4 |
| `Algemeen.lean` | 108 | 9 | 6 | 1 |
| `AndereWettelijkeRechten.lean` | 134 | 14 | 9 | 5 |
| `Begunstigden.lean` | 60 | 15 | 1 | 1 |
| `Erfgenamen.lean` | 87 | 1 | 4 | 2 |
| `Erfopvolging.lean` | 32 | 4 | 2 | 2 |
| `Executeurs.lean` | 124 | – | 11 | 2 |
| `LastenEnVoorwaarden.lean` | 49 | 2 | 0 | 0 |
| `Legaten.lean` | 61 | 6 | 1 | 0 |
| `LegitiemePortie.lean` | 99 | 16 | 4 | 4 |
| `LegitiemeVordering.lean` | 96 | 12 | 2 | 2 |
| `TestamentairBewind.lean` | 143 | 4 | 5 | 5 |
| `UitersteWil.lean` | 60 | 5 | 2 | 1 |
| `VerdelingNalatenschap.lean` | 14 | 1 | 0 | 0 |
| `Vereffening.lean` | 191 | 7 | 3 | 1 |
| `Versterf.lean` | 29 | 1 | 1 | 1 |
| `VormUitersteWil.lean` | 124 | 1 | 1 | 0 |
| `WettelijkeVerdeling.lean` | 66 | 4 | 2 | 2 |
| `Wilsrechten.lean` | 61 | 6 | 1 | 0 |
| `Boek5/Erfpacht.lean` | 86 | – | 11 | 5 |
| `Boek7/Schenking.lean` | 72 | – | 2 | 2 |
| `Samenhang/ErfrechtEnGemeenschap.lean` | 32 | – | 2 | 1 |
| Samen | 1842 | 108 | 80 | 41 |

De 41 die overblijven, veranderen de uitkomst niet, of alleen voor een geval dat niet bestaat:
- *een* of *alle* bij een einddag of beslissing die er op dat punt altijd is, of bij zekerheid die niet is gevraagd (17);
- een verlenging of later tijdstip dat ontbreekt en dan als dag 1 telt in plaats van dag 0, binnen een maximum, en een standaardwaarde voor een element dat er altijd is (5);
- een argument dat voor dat geval niet meetelt, zoals de ouders en de Staat bij de kosten van een bewind, en een voorwaarde die ernaast al is vervuld (8);
- een grens die de regel ernaast al dekt: 21 jaar in `art4_35_studieGedekt` en de zesde graad in `Stamtak.verdeel` (3);
- een ander gelijk gewicht of rangnummer, en de graad van de echtgenoot, die er geen heeft (3);
- behoeftigheid in `art4_35_studieGedekt` (1): die telt alleen bij een band die een echtgenoot met een kind van de erflater niet kan hebben;
- de dag waarop de canon in een voorbeeld verviel (4).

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

Om te hergebruiken: `art5_2_kanOpeisen` met een `Houdtitel` (ook retentierecht), `Eigenaarsgebruik.vrij`, `Toestemming.voldoende` (toestemming of een machtiging van de kantonrechter), `Splitsingsakte.voldoet` (met tekening), `Splitsingsakte.inhoudVoldoet` (alleen 5:111 en 5:112), `gebouwKantonrechter` en `Appartementsverdeling.bijdragen`.

### Nog niet gekoppeld in Boek 5

- **5:12**: het Besluit gevonden voorwerpen (BWBR0005172) staat niet in Lean. Welke zaken niet kostbaar zijn, wie is vrijgesteld van aangifte, welke instelling met een gemeente is gelijkgesteld en welke niet afgehaalde zaken als gevonden gelden, is daarom invoer. Onder a geeft alleen de bevoegdheid om nadere regels te stellen en heeft geen eigen regel.
- **5:21 lid 3, 5:33, 5:40, 5:109, 5:121, 5:126, 5:127a en 5:147**: `vereist` naar de Wet luchtvaart, Omgevingswet, Kadasterwet, Wet op het financieel toezicht en het Wetboek van Burgerlijke Rechtsvordering; die artikelen staan nog niet in Lean.

### Gekozen lezingen in Boek 5

- **5:1 lid 2**: ook een vordering uit een contract is een recht van een ander, maar wie alleen die schendt, maakt daardoor nog geen "inbreuk op een recht" in de zin van 6:162.
- **5:2 met 3:295**: raakt een zaak uit de macht van wie haar met een retentierecht vasthield, dan kan die haar ook opeisen bij iemand met een gebruiks- of pandrecht waartegen het retentierecht werkt, ook als de eigenaar dat recht moet dulden. Andere lezing: hij staat precies gelijk met de eigenaar.
- **5:5 lid 1 onder c en 5:12 onder c**: een met een gemeente gelijkgestelde instelling kan een vondst ook opvorderen, als de gelijkstelling dat omvat. Andere lezing: alleen een gemeente kan dat.
- **5:6 lid 1**: zijn aangifte en mededeling beide gedaan, dan loopt het jaar vanaf de eerste. Wie van aangifte is vrijgesteld en haar toch doet, hoeft dat niet met bekwame spoed te doen; ook dan begint het jaar. Andere lezing: alleen een spoedige aangifte telt.
- **5:7**: wie de zaak ter plaatse afgeeft, doet daarmee ook de mededeling van 5:5 lid 1 onder b, die op tijd is als dat met bekwame spoed gebeurt. Andere lezing: die moet apart worden gedaan. Was de afgifte te laat voor 5:7 en houdt de winkelier de zaak voor de vinder, dan is zij nog in de macht van de vinder (5:6 lid 1).
- **5:9**: de verplichting tegenover een vinder die eigenaar werd, vervalt met de maand van 5:11.
- **5:13 lid 3**: een mededeling terstond aan wie de ontdekker als eigenaar mocht beschouwen, telt als aangifte. De vrijstelling van 5:12 onder c geldt niet voor de ontdekker van een schat. Andere lezing: "overeenkomstig artikel 5 lid 1 onder a" neemt die vrijstelling mee.
- **5:14 lid 3**: wijzen waarde en verkeersopvatting een andere hoofdzaak aan, dan beslist de verkeersopvatting.
- **5:28 lid 2**: "aan wie het onderhoud is overgenomen" is gelezen als "van wie".
- **5:29**: een overstroming geldt tot tien jaar als tijdelijk. Of het land nog onder water staat en de drooglegging niet is begonnen, wordt bekeken op de dag dat de tien jaar vol zijn. Een latere drooglegging draait de verplaatsing niet terug; vanzelf droogvallen is een nieuwe verschuiving. Een vastlegging van na die dag maakt de verplaatsing niet vanzelf ongedaan (5:30 lid 1), tenzij de akte zelf een andere grens beschrijft (5:31 lid 3). Andere lezing: de rechter kan eerder vaststellen dat de overstroming blijvend is.
- **5:36 en 5:59**: "niet bevaarbaar" geldt voor elke watergang. Andere lezing, naar de letter: alleen voor stromend water, zodat een bevaarbare gracht er wel onder valt.
- **5:42 lid 4**: voor beplanting die niet boven de scheidsmuur uitkomt, is geen vergoeding verschuldigd. Andere lezing: de toestand blijft ongeoorloofd volgens lid 1.
- **5:49 lid 1**: regelt een verordening of gewoonte de wijze of hoogte anders, dan kan de afscheiding worden gevorderd zoals die haar geeft. Andere lezing: de vordering vervalt in zoverre. De twee meter geldt alleen voor de scheidsmuur, niet voor een andere wijze van afscheiden.
- **5:50 lid 4**: of de nabuur wegneming kon vorderen, wordt bekeken op de laatste dag van de verjaringstermijn; een muur van daarna telt niet.
- **5:57 lid 1 en 5:58 lid 1**: "vooraf te betalen of te verzekeren" is voor het gebruik van de weg of leiding; de rechter kan eerder toewijzen. Andere lezing: voor de aanwijzing zelf.
- **5:58 lid 1**: een leiding is alleen toewijsbaar als zij nodig is, omdat zij anders door lid 2 meteen zou vervallen. Andere lezing, naar de letter: lid 1 vraagt alleen dat de eigenaar "wil aanvoeren".
- **5:60**: alle eigenaars van elk erf moeten deelgenoot zijn, en elke deelgenoot moet een erf hebben.
- **5:67 lid 2**: alleen bij werk in de muur kan de ander eerst deskundigen verlangen. Andere lezing: ook bij aanbouwen.
- **5:71 lid 1**: een plicht tot aanbrengen bestaat alleen naast een last om te dulden of niet te doen ("bovendien"); een onderhoudsplicht (lid 2) kan de enige last zijn.
- **5:75 lid 6**: is het aangebrachte mandelig, dan mogen beiden het gebruiken, haalt niemand het alleen weg en delen zij het onderhoud naar hun aandeel (5:65). Over gebruik en onderhoud kan een beheersregeling anders bepalen (5:69). Wat de vestigingsakte in afwijking van lid 3 en 4 bepaalt, telt dan niet.
- **5:81 lid 1 en 5:97 lid 2**: zolang aan een voorwaarde van de rechter niet is voldaan, verandert het recht niet. Andere lezing: hij kan ook een voorwaarde stellen die achteraf iets ongedaan maakt.
- **5:82 lid 2**: "de eerste twintig jaren" zijn voorbij op dezelfde datum twintig jaar later, net als bij 5:78 onder b.
- **5:83**: hebben meer derden een erf in gebruik, dan vervalt de erfdienstbaarheid pas als het laatste gebruik eindigt.
- **5:87 lid 2**: "in verzuim … over twee achtereenvolgende jaren" vraagt voor elk van de twee jaren verzuim in de zin van 6:81.
- **5:89 lid 2**: de akte kan geen andere bestemming toestaan zonder toestemming; lid 1 en 3 noemen de akte, lid 2 niet. Toestemming in de akte zelf is toestemming van de eigenaar.
- **5:90 lid 1**: ook een roerend voordeel is alleen van de erfpachter als het tijdens de erfpacht opkomt; de tekst noemt de duur alleen bij vruchten. De einddag zelf hoort niet meer bij de duur: een erfpacht van vijftig jaar vanaf 1 maart 1976 loopt tot en met 28 februari 2026, zoals bij 5:98.
- **5:91 lid 1**: mag de erfpacht niet zonder toestemming worden overgedragen, dan kan er toch zonder toestemming een hypotheek op, omdat het beding bij executie niet werkt. Andere lezing: zonder toestemming is de erfpacht niet overdraagbaar en kan er ook geen hypotheek op.
- **5:94**: gelezen als 3:217, waarmee de tekst vrijwel gelijk is.
- **5:98 lid 1**: de verlengde erfpacht kan worden opgezegd zodra de afgesproken tijd om is, zonder grond uit 5:87. Andere lezing: opzeggen kan ook eerder, tegen een dag daarna.
- **5:98 lid 1 met 5:87 lid 2**: de termijn van een maand en de betekening aan de ingeschrevenen horen bij echt tekortschieten. Voert de eigenaar na verlenging tekortschieten aan dat er niet is, dan geldt zijn opzegging als een zonder grond, met een jaar en zonder betekening. Andere lezing: de aangevoerde grond beslist, en dan moet er ook in dat geval worden betekend.
- **5:99 lid 2 onder b**: per gebouw, werk of beplanting bekeken. Andere lezing: alleen als de erfpachter niets zelf bekostigde. Onder d geldt "voor zover" ook per zaak. Wat de eigenaar te vorderen heeft, gaat één keer van het totaal af (lid 3).
- **5:101 lid 2**: een "ander zakelijk recht" is elk ander recht dan dit opstalrecht zelf: elk beperkt recht, ook een ander opstalrecht, en het appartementsrecht. Andere lezing: alleen een ander soort recht, dus geen opstal op opstal.
- **5:113 lid 6**: de geldlening van de vereniging is ook voor lid 5 deelbaar, hoewel lid 6 alleen lid 2 en 3 noemt. Andere lezing: bij lid 5 telt of de prestatie zelf deelbaar is; bij geld is de uitkomst gewoonlijk gelijk.
- **5:115 lid 1**: een canon die op de dag van inschrijving opeisbaar wordt, is niet "daarna" opeisbaar en wordt niet verdeeld.
- **5:119 lid 2**: alleen een hogere premie komt voor rekening van wie verbouwde.
- **5:121 lid 1**: een bepaling dat het gebruik kan worden ontzegd, telt ook als beding van 5:112 lid 4.
- **5:121 lid 2**: verdeelt de rechter de kosten niet, dan geldt 5:113 lid 2, maar alleen voor kosten van de gezamenlijke eigenaars.
- **5:122 lid 5**: zonder verklaring van het bestuur is de koper niet beperkt aansprakelijk. Andere lezing: hij is dan nergens voor aansprakelijk. Ontbreekt in de verklaring een post, dan is hij voor die post niet aansprakelijk. De grens geldt niet voor bijdragen die na de overdracht opeisbaar worden, ook niet in hetzelfde boekjaar: de opgave noemt wat op de dag van de overdracht schuldig is. Andere lezing: de grens geldt voor alles van lid 3.
- **5:126 lid 7**: twee derde van de appartementsrechten en ook van de stemmen moet zijn overgedragen. Andere lezing: alleen de rechten tellen.
- **5:129 lid 1**: strijd met de splitsingsakte buiten de statuten maakt een besluit altijd nietig, ook als de bepaling over de totstandkoming van besluiten gaat. Andere lezing: dan is het vernietigbaar (2:15 lid 1 onder a), zoals bij de wet en de statuten.
- **5:131 lid 3 en 4**: regelen de statuten het beheer van het geld zelf, dan kan de vergadering daar niet bij besluit van afwijken. Andere lezing: lid 4 laat dat toe.
- **5:133 lid 2**: bij een tegenstrijdig belang geldt een andere voorziening uit lid 1 niet.
- **5:136 lid 4**: het geld wordt verdeeld naar de aandelen van 5:113 lid 1, niet naar de verhouding waarin de eigenaars de kosten dragen (lid 2).
- **5:136 lid 4 onder b**: na het besluit om niet te herstellen moeten drie hele maanden voorbij zijn, geteld vanaf de dag erna. Andere lezing: de dag van het besluit telt mee en uitkeren kan een dag eerder.
- **5:139 lid 2**: een voltallige en eenstemmige vergadering mag via 2:42 lid 3 ook de vijftien dagen overslaan.
- **5:139 lid 5**: een gebrek in de nieuwe tekening houdt de wijziging niet tegen, net als bij de splitsing (`Splitsingsakte.ontstaan`). Andere lezing: zonder goede tekening is er geen wijziging.
- **5:141**: een wijziging zonder vereiste medewerking of toestemming is vernietigbaar, ook als geen enkele eigenaar meewerkte; zonder akte of inschrijving is er geen wijziging. 5:145 lid 1 noemt wat 5:139 lid 1 vraagt ook "toestemming". Andere lezing: zonder medewerking van de eigenaars of het bestuur is er geen wijziging.
- **5:143 lid 2**: noemt 5:139 lid 2 niet, zodat een meerderheid de splitsing niet kan opheffen.
- **5:144 lid 1 onder d**: de dag van inschrijving telt niet mee, zoals bij 3:86 lid 3, dus voltooien kan nog op dezelfde datum drie jaar later. Andere lezing: die dag telt mee en de termijn is een dag eerder om, zoals 1:46 is gelezen.
- **5:145 lid 1**: de toestemming is pas overbodig als het bevel in kracht van gewijsde is. Andere lezing: zodra het is gegeven. Een onvervulde voorwaarde van de rechter (5:144 lid 2) maakt haar niet weer nodig.
- Een termijn waarna iets mag (5:6, 5:8) loopt tot dezelfde datum later. Een termijn waarbinnen iets moet (5:10, 5:11, 5:31) volgt de Algemene termijnenwet.

### Nagekeken in Boek 5

Op 1 januari 2027: elk lid, door een lezer die de regels niet schreef. De herstelde regels zijn daarna een of twee keer door anderen gelezen. Elke fout is hersteld met een stelling die haar vangt. Een streepje betekent dat het aantal niet is geteld.

| Artikelen | Leden | Fout in de eerste lezing | Zonder regel | Belangrijkste |
|---|---|---|---|---|
| steekproef vooraf, twintig artikelen | 56 | 7 | 4 | de eigenaar kon een verlengde erfpacht niet opzeggen (5:98 lid 1); een verzoek telde als een verleende machtiging (5:140 lid 1); de grens voor de koper gold niet tegenover de bank (5:122 lid 5) |
| 5:1–5:59 | 100 | 11 | 8 | de eigenaar kon een verpand horloge bij de pandhouder opeisen (5:2); een late aangifte telde als geen aangifte (5:13 lid 3); een poort mocht dicht ondanks een recht van weg (5:48) |
| 5:60–5:105 | – | 7 | 7 | een gezamenlijke fiets maakte een perceel mandelig (5:60); een nieuwe erfpachter stond in voor canon van voor zijn tijd (5:92 lid 1); vruchten van na het einde waren nog voor de erfpachter (5:90 lid 1) |
| 5:106–5:147 | 119 | 6 | 18 | "kennelijk" ontbrak bij de weigering van de grondeigenaar (5:106 lid 7); ondersplitsing veranderde het aantal stemmen (5:127 lid 3); een gebrek in de tekening was grond voor een bevel (5:144 lid 1 onder a) |

De artikelen van de steekproef tellen in de andere rijen niet mee. "Zonder regel" telt de meldingen van leden, zinnen of begrippen zonder volledige regel. Zij kregen er een, behalve 5:12 onder a.

De volgende lezingen vonden nog fouten, waarvan een deel door het herstel zelf. De belangrijkste: wie een vondst bij een andere gemeente inleverde dan die haar vorderde, voldeed toch (5:5 lid 1 onder c); de toelichting zei niet dat een akte zelf een andere grens dan de oeverlijn kan vastleggen (5:30 lid 1 en 5:31 lid 3); een muur van na de verjaring telde mee (5:50 lid 4); een beheersregeling over het onderhoud telde niet (5:75 lid 6); de erfpachter kreeg ook de opbrengst van de einddag (5:90 lid 1); de vereniging kon meebetalen aan later onderhoud, terwijl lid 3 alleen de eigenaars noemt (5:121); en een onvervulde voorwaarde maakte de toestemming weer nodig (5:145 lid 1). Ook die zijn hersteld. Rechtspraak en parlementaire stukken zijn niet geraadpleegd.

### Breekproef op Boek 5

Op 1 januari 2027, na het herstel, met `tools/breek.py --alles` op elk bestand. Wat de betekenis raakte, heeft daarna een stelling gekregen en is opnieuw geprobeerd.

| Bestand | Geprobeerd | Eerst gemist | Na nieuwe stellingen | Ongeldig |
|---|---|---|---|---|
| `Rechten.lean` | 17 | 0 | 0 | 0 |
| `Eigendom.lean` | 23 | 2 | 1 | 0 |
| `RoerendeZaken.lean` | 20 | 2 | 1 | 0 |
| `Vinderschap.lean` | 97 | 6 | 2 | 0 |
| `OnroerendeZaken.lean` | 27 | 0 | 0 | 0 |
| `Oeverlijn.lean` | 49 | 3 | 1 | 0 |
| `Burenrecht.lean` | 58 | 1 | 0 | 0 |
| `BouwenEnToegang.lean` | 44 | 6 | 0 | 0 |
| `Mandeligheid.lean` | 62 | 1 | 1 | 0 |
| `Erfdienstbaarheden.lean` | 86 | 6 | 1 | 0 |
| `Erfpacht.lean` | 137 | 5 | 2 | 0 |
| `Opstal.lean` | 20 | 3 | 1 | 0 |
| `Appartementsrechten.lean` | 148 | 2 | 2 | 10 |
| `VerenigingVanEigenaars.lean` | 177 | 4 | 4 | 4 |
| `WijzigingEnOpheffing.lean` | 111 | 3 | 3 | 0 |
| **Samen** | **1076** | **44** | **19** | **14** |

Wat overblijft, verandert de uitkomst niet. Dat is een oordeel, geen bewijs:

- Een einddag die er altijd is, of een lijst die nooit leeg is: 5:10 lid 1, 5:11, 5:31 lid 1, 5:87 lid 2, 5:116 lid 4, 5:121 lid 2 en 5:130 lid 2. Ook bij 5:65 en 5:140b lid 2 komt de waarde voor "ontbreekt" nooit in de uitkomst.
- Een waarde waar de gebruikte regel niet naar kijkt: of een natuurlijke vrucht opeisbaar is (5:17), het aantal schuldenaren bij hoofdelijkheid (5:77 en 5:92) en één van twee voorwaarden uit 2:23b die allebei nodig zijn (5:147 lid 3, twee keer).
- Een grens die een andere voorwaarde al trekt: gelijke waarde bij 5:14 lid 3, de bovengrens van titel 2 en lid 3 van 2:42 bij 5:124 lid 3, en 5:87 en 5:88 bij opstal, die altijd samen gelden (5:104 lid 2). `Opstal.lean` is na de nieuwe lezing van 5:101 lid 2 opnieuw geprobeerd: 18 veranderingen, en alleen deze wordt gemist.
- De dag waarop de canon in het voorbeeld `onbetaaldeCanon` opeisbaar wordt, 1 of 2 januari: de betaaltermijn loopt tot en met 1 januari, dus het verzuim begint hoe dan ook op 2 januari.

## Boek 6: verbintenissenrecht

Toestand 9 december 2026 van BWBR0005289. De bestanden staan in `Boek6/`. Wat hier niet staat, staat in de tabel onder [Boeken 2, 6, 7 en 10](#boeken-2-6-7-en-10-overige-regels-en-definities).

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
| 5 Handelaar en consument | 6:230g–6:230n, 6:230t lid 1 en 2, 6:230u, 6:230v lid 1–7, 6:230w lid 2 | `Consumenteninformatie.lean`, `Overeenkomst.lean` (6:230g) |
| 5 Bedenktijd | 6:230o–6:230t, 6:230v lid 8 | `Bedenktijd.lean` |
| 5 Financiële diensten op afstand | 6:230w–6:230z | `FinancieleDienstOpAfstand.lean` |
| 5 Algemene voorwaarden | 6:231–6:247 | `AlgemeneVoorwaarden.lean` (6:231 onder a, 6:238 lid 2), `ToetsingVoorwaarden.lean` |
| 5 Rechtsgevolgen van overeenkomsten | 6:248–6:260 | `GevolgenOvereenkomst.lean` |

### Om te hergebruiken in Boek 6, 7 en 8

- `Schadepost.komtInAanmerking` en `Schadebegroting.vergoeding`: welke schade telt en wat er na voordeel, eigen schuld, een maximum en matiging overblijft. `EigenSchuld` en `art6_102_onderling` verdelen tussen personen.
- `Geldschuldplaats.plaats`, `Geldbetaling.betaaldOp` en `Koersbron.omgerekend` voor waar, wanneer en in welk geld is betaald; `Handelsvertraging.rente` voor bedrijven en overheden.
- `Verrekeningsverklaring.rest` en `RekeningCourant` voor verrekening.
- `Nevenrecht.gaatMee`, `Verweermiddel.tegenwerpbaar` en `Subrogatiegrond.overgegaan` bij een andere schuldeiser; `Schuldoverneming.werktVanaf` en `Contractsoverneming.overgegaanOp` bij een andere schuldenaar.
- `OnrechtmatigeDaad.vergoedingsplicht`, `Dader.toerekenbaar`, `Werkverband.aansprakelijk` en `Risicobron.vestigt` met `Risicobron.wie` voor wie waarvoor betaalt; `gebruikerOp` zoekt wie op een dag gebruikers of exploitanten waren. `Productgeval.aansprakelijk` voor producten.
- `Oneerlijkheidsgrond.oneerlijk` met `Handelspraktijk.overeenkomst` voor misleiding en agressie; `Kartelvordering.laatsteDag`; `Aansprakelijkheidsregel.alleenVoorSlachtoffer` voor wat bij verhaal en subrogatie (Boek 7) niet telt; `Belangenbehartiging.zaakwaarneming`.
- `Consumentencontract.regelGeldt` (welke consumentenregels gelden), `Informatieverstrekking.voldoet`, `Bedenktijd.laatsteDag` en `Consumentencontract.ontbonden` voor Boek 7; `Voorwaardengeval.vernietigbaar` met `ZwartBeding` en `GrijsBeding`; `Contractregel.geldt`, `KwalitatieveVerplichting.bindt`, `Derdenbeding.vanaf` en `Omstandighedenverzoek.toewijsbaar`.

### Zonder regel in Boek 6

- 6:113, 6:196b en 6:196c: vervallen.
- 6:64: tijdelijke onmogelijkheid tijdens het verzuim van de schuldeiser. Voor ontbinding is zij wel uitgewerkt (6:266 lid 2).
- 6:92 en 6:93: van de afwijkende afspraken is alleen de boete naast de schadevergoeding uitgewerkt.
- 6:110, tweede zin, en 6:230k lid 2, tweede zin: een bevoegdheid om bedragen of nadere regels vast te stellen.
- 6:125: hoe hoog de schade door een koersdaling is.
- 6:229: er is een regel, maar geen koppeling met de vernietiging in Boek 3.

Deze begrippen zijn alleen een definitie. Zij omschrijven een woord, geven een open norm of verwijzen naar een andere regeling; of iets eronder valt, is een feit dat de regels als invoer krijgen.

- 6:184a lid 1 onder f, g, i, j, s en t: verwijzingen naar EU-recht.
- 6:193a lid 1 onder c, e, f, j, k, l, n, o, p, v, w, x en y: onder meer product, besluit over een overeenkomst, professionele toewijding, rangschikking en software-update.
- 6:230a: bevoegde instantie, centraal loket, vergunning en vergunningstelsel; 6:230fa onder a en c: personen met een handicap en dienstverlener.
- 6:230g lid 1 onder j tot en met p, t tot en met x en z tot en met ad: onder meer openbare veiling, commerciële garantie, duurzaamheid, persoonsgegevens, onlinemarktplaats en interoperabiliteit. Een digitale dienst (onder y) valt onder `Contractsoort.dienst`.

Deze regelingen staan nog niet in Lean, zodat de verwijzing ernaar niet is gekoppeld:

- 6:175, 6:176 en 6:197: de afdelingen van Boek 8 over gevaarlijke stoffen. Of Boek 8 iemand aansprakelijk maakt, is invoer.
- 6:184a–6:193j: Geneesmiddelenwet, Prijzenwet, de genoemde EU-verordeningen en Richtlijn 97/67/EG, de verdragen over kernenergie en 7:502.
- 6:193k: Mededingingswet, Verordening (EG) nr. 1/2003 en het VWEU.
- 6:197 lid 1: Wet arbeidsongeschiktheidsverzekering zelfstandigen, Wet werk en arbeidsondersteuning jonggehandicapten, Algemene nabestaandenwet, Wet langdurige zorg, Wet maatschappelijke ondersteuning 2015, Wet arbeidsongeschiktheidsvoorziening militairen, Verhaalswet ongevallen ambtenaren en Wet privatisering ABP.

### Gekozen lezingen in Boek 6

- **6:11 lid 3**: of de verjaring "had kunnen" worden ingeroepen, hangt af van voltooiing en afstand op het moment dat de bijdrageplicht ontstond. Of iemand het deed, telt niet.
- **6:13**: de betaler deelt mee in de omslag, ook bij lid 2. Er wordt naar beneden afgerond op centen; de rest wordt niet omgeslagen.
- **6:27**: een onzorgvuldigheid op de dag van aflevering telt als gebeurd voor de aflevering.
- **6:35 lid 2**: de schuldenaar is bij betaling door een derde alleen bevrijd als de derde én hijzelf aan 6:34 voldoen ("ook wat hem betreft"). Andere lezing: alleen de schuldenaar telt. Rechtspraak en parlementaire stukken zijn niet geraadpleegd.
- **6:40**: het verval werkt alleen tegen de schuldenaar. Was vroeg aflossen uitgesloten, dan geeft zijn eigen verval hem dat recht niet.
- **6:43 lid 1**: wat na de aangewezen schuld overblijft, wordt niet vanzelf op andere schulden toegerekend. Andere lezing: voor die rest geldt lid 2 (`art6_43_overschotNaAanwijzing`).
- **6:49**: opschorten kan alleen als de schuldenaar eiste wat hij niet kreeg; bij een losse kwijting alleen als hij bewijs of zekerheid verlangde.
- **6:51 lid 1**: de vrije keuze geldt voor zekerheid uit de wet. Laat een bijzondere bepaling de rechter de soort vaststellen, zoals 1:363, dan gaat die voor; dat is niet gemodelleerd.
- **6:96 lid 2 onder c**: ook een bedrijf is pas incassokosten verschuldigd na verzuim; de vervroegde gevolgen van 6:80 zijn niet genoeg. Andere lezing: dat geldt alleen voor de consument van lid 6.
- **6:96 lid 3 en 5**: art. 241 Rv geldt niet voor de incassokosten van een consument, maar wel voor die van een ander. Andere lezing: art. 241, tweede volzin, Rv zondert deze kosten uit voor elke schuldenaar.
- **6:96 lid 8**: de zes maanden gaan over de dag van de eerdere aanmaning. Andere lezing: zij gaan over het onbetaald blijven; dan telt een oudere aanmaning mee zolang de termijn openstaat.
- **6:98 en 6:109**: of schade is toe te rekenen en of een gevolg kennelijk onaanvaardbaar is, is een oordeel en dus invoer.
- **6:100, 6:101, 6:109 en 6:110**: eerst het voordeel eraf, dan de verdeling naar schuld, dan een wettelijk maximum en als laatste de matiging. De wet geeft geen volgorde, en zij maakt uit (`Schadebegroting.volgorde`).
- **6:106 onder c**: "tot in de tweede graad" is tot en met de tweede graad, zoals bij 3:46.
- **6:107a**: eerst gaat het loon van de schade af, dan volgt de verdeling naar eigen schuld, zoals bij 6:100 en 6:101. Andere lezing: eerst verdelen en dan het hele loon aftrekken (`art6_107a_eigenSchuld`).
- **6:119 lid 3**: de afgesproken en de wettelijke rente worden vergeleken als bedragen over hetzelfde tijdvak, dus met rente op rente. Andere lezing: vergelijk de rentevoeten.
- **6:119a lid 4**: spreekt de schuldenaar zich niet uit en is de keuringstermijn te lang, dan telt de toegestane termijn. Andere lezing: het beding is nietig en er is geen keuringstermijn.
- **6:119a lid 5 en 6:119b lid 5**: een te lange betaaltermijn telt niet, zoals lid 6 van 6:119a uitdrukkelijk zegt; dan geldt lid 2. Andere lezing: de termijn wordt ingekort tot het maximum.
- **6:119a lid 6**: alleen de balansdata tot en met de dag waarop de termijn is overeengekomen, tellen. "Die periode" is het laatste paar balansdata waarop de schuldenaar te groot was. De eis aan de cijfers geldt ook voor een schuldeiser die natuurlijk persoon is.
- **6:119a lid 7 en 8**: verzuim van de schuldeiser en vertraging die niet is toe te rekenen, tellen dag voor dag.
- **6:119b lid 5**: "langer" en "gerechtvaardigd" moeten beide; ook dan is zestig dagen het maximum.
- **6:130 lid 1**: verrekent de schuldenaar voordat een stille cessie hem is meegedeeld, dan telt zij voor hem niet (3:94 lid 3, `Cessie.wisselVoorSchuldenaar`). Verrekent hij daarna, dan telt de dag waarop de vordering overging (`art6_130_stilleCessie`), ook al kende hij die niet. Andere lezing: dan telt de dag van de mededeling.
- **6:130 lid 2**: bij een beperkt recht telt de dag van de mededeling. Andere lezing: de dag van de vestiging.
- **6:131 lid 1**: een verjaarde vordering is te verrekenen als de bevoegdheid er al voor de verjaring was.
- **6:134**: wie voor een deel van de schuld bevoegd is te verrekenen, kan de ontbinding haar werking ontnemen. Andere lezing: voor de rest blijft de ontbinding staan.
- **6:140 lid 3**: zonder volledige opgave van de nieuwe posten komt het saldo niet vast te staan. Andere lezing: het staat vast, behalve voor de vergeten post.
- **6:140 lid 4**: de vijf jaar lopen naar de letter een dag langer dan bij 3:307 (`art6_140_lid4_verjaring`). Andere lezing: hetzelfde als 3:307.
- **6:146 lid 1 en 6:147**: is het verweer bij één verkrijger weg, dan ook bij wie na hem komt, zelfs als die het kende.
- **6:146 lid 2**: onbekwaamheid werkt tegen de verkrijger als hij haar kende, het papier haar toonde of zij in het register stond.
- **6:153**: rente over een tijdvak loopt dag voor dag; de dag van de overgang telt nog voor de oude schuldeiser.
- **6:155**: tussen de oude en de nieuwe schuldenaar gaat de schuld over zodra zij het eens zijn. Een toestemming van vóór de kennisgeving is een toestemming bij voorbaat (6:156) en vraagt voor de werking tegen de schuldeiser een schriftelijke kennisgeving. Andere lezing: 6:156 lid 1 stelt dan de hele overgang uit.
- **6:157 lid 4**: "bedongen rechten" is gelezen als "bedongen renten".
- **6:159 lid 1 en 3**: medewerking van vóór de akte is medewerking bij voorbaat en vraagt volgens 6:156 lid 1 een schriftelijke kennisgeving. Andere lezing: wie voor precies deze overdracht al tekende, werkte gewoon mee, en het contract gaat over op de dag van de akte.
- **6:165 lid 1**: bij een nalaten beslist een oordeel of een geestelijke of lichamelijke tekortkoming de schuld wegneemt; een oorzaak die voor rekening van de dader komt, blijft dan over.
- **6:165 lid 2**: "de dader" is die van lid 1, die onder invloed van een geestelijke of lichamelijke tekortkoming iets deed; voor een ander, en bij een nalaten, geldt 6:102. Dader en derde delen alleen de schade waarvoor beiden aansprakelijk zijn.
- **6:166 lid 2**: gelijke delen zijn naar beneden afgerond op hele centen.
- **6:167 lid 3**: ook de tweede zin, over verhaal, gaat alleen over het geval van lid 2.
- **6:168 lid 3**: na een afwijzing volgens lid 1 kan het verbod alleen alsnog als de vergoeding of zekerheid uitblijft, zolang de gedraging behoort te worden geduld.
- **6:173, 6:174 en 6:179**: of de bezitter ook bij kennis van het gevaar niet aansprakelijk was geweest, is een oordeel en dus invoer.
- **6:174 lid 3**: een ondergronds werk dat nooit in een bedrijf is gebruikt, valt onder lid 1, of bij erfpacht onder de eerste zin van lid 2.
- **6:175 lid 2 en 3**: de bewaarder, vervoerder of leidingbeheerder komt in de plaats van de gebruiker; tussen een bewaarder en een leidingbeheerder kiest de tekst niet, en dan zijn beiden aansprakelijk.
- **6:175 lid 2 met 8:621, 8:1031, 8:1211 en 8:1671**: Boek 8 zet 6:175 opzij voor een stof aan boord die voor Boek 8 als gevaarlijke stof is aangewezen, ook als de eiser een exploitatieovereenkomst heeft. Andere lezingen: het geldt voor elke stof van 6:175, en bij een exploitatieovereenkomst geldt 6:175 weer (`StofAanBoord.boek8Geldt`).
- **6:175 lid 6**: een ingedeelde stof kan altijd worden aangewezen. Voor een andere stof beslist het oordeel van de regering. Andere lezing: alleen als zij al aan de omschrijving van lid 1 voldoet.
- **6:176 lid 5**: de aansprakelijke exploitant komt voor 6:173 en 6:175 in de plaats van de bezitter en de storter, ook als de stort niet wettelijk is toegelaten. Andere lezing: bij een illegale stort is de storter naast de exploitant aansprakelijk. De tweede zin geldt alleen voor schade door verontreiniging. Andere lezing: ook voor ander gevaar, zoals een ontploffing.
- **6:177 lid 2 onder b**: "daarmee niet bekend was of behoorde te zijn" slaat op het ontbreken van de vergunning bij de opdrachtgever.
- **6:177 lid 7**: alleen art. 5.1 en 5.2 van de Woo houden een passage gesloten, want alleen die noemt het lid, ook als 8.8 Woo ze opzijzet. Andere lezing: wat volgens de Woo om een andere reden gesloten is, blijft dat ook hier.
- **6:177a lid 3**: in een aangewezen gebied hoeft niet meer te worden getoetst of de schade naar haar aard door bodembeweging kan zijn ontstaan; de medewerking van lid 2 blijft nodig.
- **6:178 onder e**: opzet van een ondergeschikte of opdrachtnemer (6:170 en 6:171) bevrijdt niet van 6:175–6:177. Andere lezing: dan blijft alleen 6:170 of 6:171 over.
- **6:184a–6:193**: alleen het nieuwe recht is uitgewerkt. Voor producten van vóór 9 december 2026 geldt het oude ([Overgangswet](../OvergangswetNieuwBurgerlijkWetboek/README.md) 189aa); dat ontbreekt.
- **6:184a lid 1 onder h**: uitgezonderd zijn postdiensten en vervoersdiensten, niet de bedrijven die ze aanbieden. Een pakketbedrijf dat ook opslaat en inpakt, is daarvoor fulfilmentdienstverlener.
- **6:187 lid 1**: voor een component staat de fabrikant van het product alleen in als hij zeggenschap over het product heeft; dat hij updates kan leveren, is genoeg. De importeur en de distributeur staan in voor elk gebrekkig product, ook als de fabrikant niets over de component te zeggen had (`Productketen.gebrekkigProduct`). Andere lezing: "gebrekkig product" betekent overal hetzelfde.
- **6:187 lid 1 onder b**: "de fabrikant" die zeggenschap heeft, is die van het product, zoals in 6:184a lid 2, of wie volgens lid 2 door zijn wijziging als fabrikant geldt. Schade door de losse component zelf valt onder a, met een eigen `Productketen`.
- **6:187 lid 2**: wie een product ingrijpend wijzigt, geldt niet als fabrikant als de fabrikant zeggenschap heeft over die wijziging. Dat hij updates kan leveren, telt alleen als de wijziging zelf een update is; naar de letter van 6:184a lid 2 onder b zou het altijd tellen.
- **6:187 lid 3**: zolang niemand de distributeur om een naam vroeg of de maand nog loopt, is hij niet aansprakelijk. De Algemene termijnenwet verlengt die maand.
- **6:188 lid 2 en 3**: het vermoeden van lid 2 onder a geldt al als de gedaagde de gegevens volgens art. 194 Rv moest geven, ook zonder bevel van de rechter (195 Rv). "Vastgesteld" in lid 3 is ook een gebrek dat volgens lid 2 of 4 wordt vermoed.
- **6:191 en 6:191a**: de termijnen beginnen op de dag zelf ("de aanvang van de dag waarop"), dus een dag eerder dan bij 3:310.
- **6:191a lid 1 onder b**: na een ingrijpende wijziging tellen de tien jaar voor iedereen vanaf de dag daarna. Of het nieuwe recht geldt, hangt af van het product waarvoor de aangesprokene zelf instaat.
- **6:193c lid 2**: de eis dat de consument anders had besloten, geldt alleen voor onder b, omdat de zin in de tekst bij dat onderdeel hoort. Andere lezing: hij geldt voor alle onderdelen, zoals in de richtlijn.
- **6:193f onder d**: de genoemde artikelen van de Geneesmiddelenwet zijn vervallen; het onderdeel maakt dus niets essentieel.
- **6:193g**: elk onderdeel is een constructor; de voorwaarden en uitzonderingen die de tekst noemt, zijn invoer. Bij "bedrieglijk" is een onware bewering genoeg. Onder f hoort de bedoeling een ander product aan te prijzen bij alle drie de gevallen, zoals in de richtlijn. Onder ab mag een keurmerk als er een certificeringsregeling achter zit of de overheid het heeft ingesteld.
- **6:193m lid 2 en 4**: een kleine onderneming die ook immuniteit kreeg, houdt beide beperkingen en is dus alleen jegens haar afnemers aansprakelijk. Andere lezing: lid 4 gaat voor, en zij is het ook jegens haar leveranciers.
- **6:193o lid 3**: kunnen de anderen niet de hele rest betalen, dan is de schikkende partij naast hen voor de hele rest aansprakelijk ("ook aansprakelijk voor deze schade"). Andere lezing: alleen voor het tekort.
- **6:193s**: vijf jaar vanaf de laatste van twee dagen: het einde van de inbreuk en de bekendheid.
- **6:193t lid 2**: de verlenging telt vanaf het einde van de gewone termijn en geldt alleen als de procedure begon voordat die voorbij was.
- **6:194**: lid 2 en 3 zeggen ook voor een beroep of organisatie wanneer een mededeling misleidend is, maar onrechtmatig is zij alleen jegens wie in zijn bedrijf handelt (lid 1). Andere lezing: lid 2 en 3 beschermen hen ook.
- **6:200**: is een deel van het belang niet goed behartigd, dan is dat een aparte waarneming.
- **6:202**: stelt de zaakwaarnemer een termijn en zwijgt de belanghebbende, dan verliest deze zijn recht niet, en hij kan ook daarna nog goedkeuren (`art6_202_zwijgen`). De wet zegt niet wat er dan gebeurt. Andere lezing: het recht vervalt, zoals bij 3:55 lid 2.
- **6:216**: "deze en de volgende vijf afdelingen" is gelezen als heel titel 5. Naar de letter vallen de afdelingen 4 en 5 erbuiten (`art6_216_telling`).
- **6:220 lid 1**: gewichtige redenen heffen alleen de onherroepelijkheid van 6:219 lid 1 op. Is de uitloving aanvaard of de aanvaarding verzonden, dan is herroepen te laat (6:219 lid 2, `art6_220_alAanvaard`).
- **6:220 lid 2**: de schadeloosstelling geldt voor elke uitloving, ook zonder bepaalde tijd. Mocht de uitloving niet worden herroepen, dan blijft het aanbod staan en is er geen schadeloosstelling.
- **6:227c lid 2**: "tijdig" bevestigen is hetzelfde als "zo spoedig mogelijk". Een te late bevestiging maakt de verwerping van een aanbod niet ongedaan.
- **6:230fc lid 2**: een ingrijpende wijziging of een onevenredige last is elk op zichzelf genoeg. Letterlijk gelden de eisen al als een van beide ontbreekt; dan zou lid 3, over de last alleen, weinig zin hebben.
- **6:230h lid 2 onder a**: wie met persoonsgegevens betaalt, heeft geen verbintenis tot betaling, zodat de grens van € 50 niet geldt. Voor financiële contracten aan de deur geldt die grens wel.
- **6:230i lid 2**: Verordening (EEG, Euratom) nr. 1182/71, die een termijn verlengt als hij in een weekend of op een feestdag afloopt, is niet uitgewerkt. `verschuif` in `Bedenktijd.lean` is de plek waar zij komt; zonder haar telt de dag zelf.
- **6:230m lid 1 onder l en w**: de herinnering aan de conformiteit is alleen nodig bij een zaak, onderscheidenlijk digitale inhoud.
- **6:230n lid 3**: verzwegen kosten onder e tellen mee voor de grens van € 50. Andere lezing: alleen de afgesproken prijs telt.
- **6:230oa**: de ontbindingsfunctie is alleen nodig als de consument een recht van ontbinding heeft (6:230m lid 1 onder h).
- **6:230s lid 6**: ook lid 2 en 4 blijven gelden, al noemt lid 6 alleen lid 3 en 6:230r lid 3.
- **6:230u**: het verbod geldt niet voor een aanbod aan de deur van ten hoogste € 50 (6:230h lid 2 onder a), ook niet via 6:230z lid 7. Andere lezing: 6:230h spreekt van een overeenkomst en niet van een aanbod.
- **6:230x lid 1 en 2**: de dag van het sluiten telt niet mee, zoals bij 6:230o. Andere lezing: "vanaf de dag waarop" telt die dag wel mee.
- **6:230x lid 7**: komt de informatie te laat, dan eindigt de termijn hoe dan ook twaalf maanden en veertien dagen na het sluiten, ook als zij vlak daarvoor komt. Andere lezing: dan loopt nog de volle termijn. De grens geldt niet als alleen het bericht van lid 2 laat komt, of als de consument niet over zijn recht is geïnformeerd.
- **6:230z lid 4**: een kredietgever is wie in beroep of bedrijf krediet verleent, zoals in 7:57 lid 1 onder b; 6:230z omschrijft het woord zelf niet.
- **6:230z lid 6**: "bij vernietiging van de overeenkomst" hoort bij beide delen van de zin; een gewoon aflossingsbeding is dus niet nietig.
- **6:230z lid 7**: het verbod geldt niet voor fondsvorming voor een uitvaart, die 6:230w lid 1 apart noemt. Andere lezing: dat is een vergissing.
- **6:235 lid 1 onder b**: het hoogste van het feitelijke aantal en dat in het handelsregister telt.
- **6:236 en 6:237**: tegenover een ander dan een consument tellen de lijsten niet mee; wat zij daar voor de open norm betekenen, is een oordeel.
- **6:236 onder r**: het verbod op een vast opzegmoment geldt voor contracten van onder j, p en q, dus ook voor een proefabonnement (onder s). Andere lezing: onder r noemt s niet, dus het valt erbuiten.
- **6:242 lid 4**: "door de wet als onredelijk bezwarend aangemerkt" is niet alleen de zwarte lijst, maar ook strijd met een dwingende wetsbepaling (6:240 lid 1, tweede zin) en een beding van 7:6 lid 2. Het gaat om de wet van nu. Andere lezing: alleen 6:236.
- **6:247**: handelt een van beide partijen niet in beroep of bedrijf en is de wederpartij geen consument, dan beslist het toepasselijke recht.
- **6:252 lid 2**: zonder gekozen woonplaats werkt het beding toch. "Vereist" noemt de wet alleen de akte en de inschrijving.
- **6:252 lid 3**: valt de inschrijving op dezelfde dag als de verkrijging of het beslag, dan telt zij als eerder. De wet kijkt naar het tijdstip.
- **6:253 lid 2**: vallen aanvaarding en herroeping op dezelfde dag, dan gaat de aanvaarding voor.
- **6:255 lid 1**: wie het beding afwees, kan het alsnog aanvaarden zolang niemand anders geldt als aangewezen. Andere lezing: na een afwijzing is het voor hem voorbij. De maker kan pas aanwijzen als vaststaat dat het beding voor de derde geen gevolg heeft; een eerdere aanwijzing of een termijn die toen al om was, telt ook later niet. Andere lezing: beide werken dan alsnog.
- **6:258 lid 1 en 6:260 lid 2**: de rechter kan alleen zijn eigen wijziging of ontbinding laten terugwerken. Stapt een partij zelf uit het contract, dan werkt dat vanaf haar eigen verklaring. Andere lezing: de rechter kan ook die ontbinding laten terugwerken.
- **6:259 lid 2**: elk los tijdvak telt in volle kalenderjaren en de dagen die overblijven; de wet zegt niet hoe tijdvakken worden opgeteld. Waren de tien jaar al vol, dan kan de rechter het nieuwe contract vanaf de dag van het sluiten wijzigen.

### Nagekeken in Boek 6

Op 1 januari 2027: elk lid, door een lezer die de regels niet schreef. De herstelde regels zijn daarna nog een tot vier keer door anderen gelezen. Bijna elke fout is hersteld met een stelling die haar vangt. Een streepje betekent dat het aantal niet is geteld.

| Artikelen | Leden | Fout in de eerste lezing | Zonder regel | Belangrijkste |
|---|---|---|---|---|
| steekproef vooraf, twintig artikelen | 44 | 10 | – | wie de keuzetermijn liet verlopen, kreeg met één brief alle rechten terug (6:88 lid 2); een winst van nul gaf geen schadevergoeding (6:104); verwijzen naar een website kon zonder instemming (6:234 lid 3) |
| 6:1–6:51 | 92 | 7 | 5 | nodeloos gebruik hield de overgang van de keuze tegen (6:19 lid 3); aflevering wiste een eerdere onzorgvuldigheid uit (6:27); de schuldenaar mocht door zijn eigen verval vroeg aflossen (6:40) |
| 6:52–6:94 | – | 3 | 6 | tegen een eigenaar golden 6:52, 6:54 en 6:55 niet (6:57); de boete verviel bij te late nakoming (6:93); alleen blijvende onmogelijkheid telde vooraf (6:80 lid 1 onder a) |
| 6:95–6:126 | – | 5 | 7 | de billijkheidscorrectie ontbrak bij de verdeling (6:102); de nauwe band moest er bij letsel al zijn (6:107 lid 2 onder g); twee balansdata en de cijfers van beide partijen (6:119a lid 6) |
| 6:127–6:161 | – | 4 | 7 | verjaring hield een verrekening tegen (6:132); een saldo stond vast voordat de redelijke tijd om was (6:140 lid 3); de laatste dag van de vijf jaar (6:140 lid 4) |
| 6:162–6:184 | 65 | 8 | 5 | de rechter moest een verbod afwijzen waar hij dat kan (6:168 lid 1); de ouder betaalde ook zonder schade (6:169); de exploitant moest informatie geven die hij niet had (6:177 lid 6) |
| 6:184a–6:193j | – | 11 | 5 | een product zonder de vereiste veiligheid gold niet als gebrekkig als er geen omstandigheid uit de lijst was genoemd (6:186); de bewijslast gold niet bij een verzoek volgens 3:305d (6:193j lid 1); ook een koop van een particulier was op deze grond vernietigbaar (6:193j lid 3) |
| 6:193k–6:230 | – | 4 | 13 | een vrijblijvend aanbod was niet te herroepen terwijl de aanvaarding onderweg was (6:219 lid 2); geen schadeloosstelling bij een uitloving zonder bepaalde tijd (6:220 lid 2); een te late bevestiging gold als tijdig (6:227c lid 2) |
| 6:230a–6:230z | 96 | 8 | 9 | de functie om te ontbinden was ook nodig zonder dat recht (6:230oa); regels over financiële diensten golden ook op kantoor (6:230w lid 2); late informatie deed een verlopen termijn herleven (6:230x lid 7) |
| 6:231–6:260 | – | 15 | 10 | een uitspraak was te wijzigen terwijl zij nog gerechtvaardigd was (6:242 lid 1); een koper kon vastzitten aan het contract van de verkoper (6:249); een aanwijzing na de termijn telde (6:255 lid 2); de tien jaar telden ook tijd waarin niemand gebonden was (6:259 lid 2) |
| 6:261–6:279 | 30 | 3 | 7 | opschorten uit vrees kon ook wie niet het eerst hoefde te presteren (6:263 lid 1); te laat nakomen nam het recht om te ontbinden weg (6:265); het verbod verviel met het verzuim van de schuldeiser (6:266) |

"Zonder regel" telt de meldingen van leden, zinnen of begrippen zonder volledige regel. De meeste kregen er een; wat overblijft, staat onder [Zonder regel in Boek 6](#zonder-regel-in-boek-6).

De volgende lezingen vonden nog fouten, waarvan een deel door het herstel zelf. De belangrijkste: een oude weigering leefde op na verzuim van de schuldeiser (6:61) of nadat de zaak door overmacht verloren was (6:81); één dag te laat telde niet (6:93 en 6:96 lid 6); een nieuw jaaroverzicht wiste een eerdere vaststelling uit (6:140 lid 4); de borg van de huurder kwam vrij als de verhuurder wisselde (6:159 lid 3); bij een illegale stort liepen twee regels uiteen (6:176 lid 5); wie wijzigde, verkocht of een platform bood, was ook zonder gebrekkig product aansprakelijk (6:187); een bevestiging zonder iets over ontbinding gold als volledig (6:230v lid 7); een latere aanvaarding ging voor een aanwijzing (6:255 lid 1); en een tijdelijk beletsel telde niet (6:266 lid 2). Ook die zijn hersteld. Rechtspraak en parlementaire stukken zijn niet geraadpleegd.

### Breekproef op Boek 6

Op 1 januari 2027, na het herstel, met `tools/breek.py --alles` op elk bestand. De twee gemiste veranderingen die de betekenis raakten (6:260 lid 2), hebben een stelling gekregen en zijn opnieuw geprobeerd.

| Bestand | Geprobeerd | Eerst gemist | Na nieuwe stellingen | Ongeldig |
|---|---|---|---|---|
| `Verbintenissen.lean` | 47 | 0 | 0 | 2 |
| `VoorwaardenEnKeuze.lean` | 48 | 0 | 0 | 0 |
| `Nakoming.lean` | 85 | 2 | 2 | 0 |
| `Schuldeisersverzuim.lean` | 47 | 0 | 0 | 0 |
| `Inbewaringstelling.lean` | 43 | 1 | 1 | 0 |
| `Tekortkoming.lean` | 141 | 1 | 1 | 0 |
| `Boetebeding.lean` | 12 | 0 | 0 | 0 |
| `Schadevergoeding.lean` | 71 | 2 | 2 | 0 |
| `Incassokosten.lean` | 36 | 1 | 1 | 0 |
| `SchadeVanNaasten.lean` | 25 | 0 | 0 | 0 |
| `VerhaalWerkgever.lean` | 4 | 0 | 0 | 0 |
| `Geldschulden.lean` | 44 | 0 | 0 | 0 |
| `WettelijkeRente.lean` | 37 | 2 | 2 | 2 |
| `Verrekening.lean` | 10 | 0 | 0 | 0 |
| `VerrekeningGevolgen.lean` | 80 | 0 | 0 | 0 |
| `OvergangVorderingen.lean` | 28 | 0 | 0 | 0 |
| `OvergangSchulden.lean` | 60 | 1 | 1 | 0 |
| `OnrechtmatigeDaad.lean` | 7 | 0 | 0 | 0 |
| `OnrechtmatigeDaadGevolgen.lean` | 36 | 1 | 1 | 0 |
| `AansprakelijkheidVoorPersonen.lean` | 23 | 0 | 0 | 0 |
| `AansprakelijkheidVoorZaken.lean` | 42 | 0 | 0 | 0 |
| `GevaarlijkeStoffen.lean` | 92 | 0 | 0 | 0 |
| `Productaansprakelijkheid.lean` | 160 | 2 | 2 | 0 |
| `OneerlijkeHandelspraktijken.lean` | 126 | 0 | 0 | 0 |
| `Mededinging.lean` | 11 | 0 | 0 | 2 |
| `MededingingSchade.lean` | 50 | 0 | 0 | 0 |
| `MisleidendeReclame.lean` | 54 | 0 | 0 | 0 |
| `Verhaalsrechten.lean` | 16 | 1 | 1 | 0 |
| `Zaakwaarneming.lean` | 18 | 0 | 0 | 0 |
| `OnverschuldigdeBetaling.lean` | 25 | 1 | 1 | 0 |
| `Verrijking.lean` | 3 | 0 | 0 | 0 |
| `AanbodEnAanvaarding.lean` | 69 | 0 | 0 | 0 |
| `ElektronischContracteren.lean` | 53 | 0 | 0 | 0 |
| `Overeenkomst.lean` | 25 | 0 | 0 | 0 |
| `ElektronischeVorm.lean` | 3 | 0 | 0 | 0 |
| `AlgemeneVoorwaarden.lean` | 10 | 0 | 0 | 0 |
| `ToetsingVoorwaarden.lean` | 187 | 6 | 6 | 0 |
| `GevolgenOvereenkomst.lean` | 131 | 8 | 6 | 0 |
| `Dienstverrichters.lean` | 51 | 0 | 0 | 0 |
| `Consumenteninformatie.lean` | 160 | 4 | 4 | 0 |
| `Bedenktijd.lean` | 72 | 1 | 1 | 0 |
| `FinancieleDienstOpAfstand.lean` | 53 | 2 | 2 | 4 |
| `Ontbinding.lean` | 83 | 4 | 4 | 0 |
| **Samen** | **2378** | **40** | **38** | **10** |

Wat overblijft, verandert de uitkomst niet. Dat is een oordeel, geen bewijs:

- Een ander lid- of artikelnummer waarvoor hetzelfde geldt: 6:73, 6:230n, 6:230o, 6:230oa, 6:230u, 6:230x en de zes artikelen in `vernietigingsregels` (6:246).
- Een waarde waar de gebruikte regel in dit geval niet naar kijkt: 6:96 lid 8, 6:102 lid 2, 6:160 lid 3, 6:197 en 6:230t lid 1 en 2.
- Nul optellen, aftrekken of verdelen, of een ander gelijk gewicht: 6:43, 6:166 lid 2, 6:211 en 6:278.
- Een geval dat de voorwaarde ernaast al uitsluit, of dat niet kan bestaan: 6:43 lid 2, 6:89, 6:119a lid 6, 6:187 lid 3, 6:250, 6:252, 6:259 lid 2 en 6:265.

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
| 1AA Digitale inhoud en digitale diensten | 7:50aa–7:50ap (ook 7:5a) | `DigitaleInhoud.lean`; 7:50ad, 7:50ae en 7:50af lid 1 in `Conformiteit.lean` |
| 1A Gebruik in deeltijd | 7:50a–7:50i | `Deeltijdgebruik.lean` |
| 2 Financiëlezekerheidsovereenkomsten | 7:51–7:55 | `FinancieleZekerheid.lean` |
| 12 Aanneming van werk | 7:750–7:769 (ook 7:757a en 7:765a) | `AannemingVanWerk.lean`, zie [titel 12](#boek-7-titel-12-aanneming-van-werk) |

Bedragen zijn in centen. Open normen (verwachte eigenschappen, redelijke termijn, bekwame tijd, ernstige overlast) zijn invoer. Rechtspraak over koop is niet geraadpleegd.
Verordening (EEG, Euratom) nr. 1182/71 over termijnen, waar 7:9 lid 4 en 7:50i lid 1 naar verwijzen, is nog niet uitgewerkt: `verschuif` geeft de dag die zij aanwijst. De modellen in de bijlagen bij Richtlijn 2008/122/EG zijn niet uitgewerkt.
Welke partijen titel 2 onder c en d van 7:52 bedoelt, hangt af van art. 1:1 Wet op het financieel toezicht en art. 212a Faillissementswet, die nog geen regel hebben; het is daarom invoer.

### Om te hergebruiken bij koop

- `Conformiteitsgebrek.telt`, `Koopgebrek.magHerstel` en `Koopgebrek.tweedeTrap` voor gebreken; `LateLevering.tekortkoming` maakt van te late levering een `Tekortkoming` van Boek 6; `Koopklacht.nogMogelijk` voor klagen en verjaring.
- `halfdwingend` voor elke bepaling waarvan niet ten nadele van één partij kan worden afgeweken; `teVeelBetaald` voor wat "geldt als onverschuldigd betaald"; `koopTussenpersoonAanspreekbaar`.
- `Woningkoop.beding` voor een beding bij de koop van een huis (7:2, 7:8 en 7:26), elk artikel met zijn eigen uitzonderingen; `eindeMetOpzet` voor een termijn die door opzet stilstaat; `gebruiksmaatstaf` voor normen en gedragscodes (7:18 en 7:50ae).
- `Doorlevering.verkregen` voor een derde die van de koper verkreeg, met de bescherming van Boek 3.

### Gekozen lezingen in titel 1, 1AA en 1A

- **7:2 lid 2**: de koper kan ook al vóór de terhandstelling van de akte ontbinden. Andere lezing: pas in de drie dagen daarna. De drie dagen volgen de Algemene termijnenwet.
- **7:5a lid 2 onder b**: een schijf met software die een gekocht apparaat nodig heeft, volgt de koop van het apparaat (lid 1 onder a); alleen een overeenkomst over de drager zelf valt buiten de kooptitel.
- **7:6a lid 5**: een garantie bindt ook de producent als het bewijs niet aan de eisen voldoet, al noemt het lid alleen de verkoper.
- **7:7 lid 2**: wie uitdrukkelijk ja zegt tegen iets dat ongevraagd kwam, sluit alsnog een overeenkomst en moet betalen. Andere lezing: ook dan ontstaat geen plicht tot betaling.
- **7:7 lid 3**: een consument stuurt een ongevraagde zaak op kosten van de verzender terug, ook als de toezending hem is toe te rekenen. Andere lezing: alleen wie de zaak mag houden.
- **7:8 en 7:26 lid 4**: bij nieuwbouw gaat 7:8 (betalen naar voortgang) als bijzondere regel voor.
- **7:9 lid 4**: een afgesproken termijn vervangt ook "onverwijld". Voor het verzuim van 7:19a telt alleen de uiterste dag.
- **7:15**: een last die de koper uitdrukkelijk aanvaardde, mag er zijn, ook als zij niet was ingeschreven; lid 2 zet alleen een algemeen beding opzij. Alleen lid 1 is beperkt tot "bijzondere" lasten.
- **7:17 lid 5 en 7:18 lid 6**: voor een gebrek volgens 7:18 is uitdrukkelijke aanvaarding nodig; dat de consument het kende, is niet genoeg.
- **7:18 lid 3**: één van de drie verweren is genoeg.
- **7:18 lid 3 onder a en 7:50ae lid 3 onder a**: "niet bekend was of redelijkerwijs niet bekend kon zijn" is gelezen als: hij kende de mededeling niet en kon haar redelijkerwijs ook niet kennen. Andere lezing, naar de letter: niet kennen is genoeg.
- **7:19a lid 1**: de aanmaning hoeft niet schriftelijk te zijn. Andere lezing: 6:82 geldt ook hier.
- **7:20 lid 2 en 7:22**: staat alleen een recht van een derde in de weg en beantwoordt de zaak verder aan de overeenkomst, dan geeft deze titel herstel of vervanging, geen prijsvermindering of ontbinding. Is de zaak daardoor ook niet geschikt voor normaal gebruik (7:17 lid 2), dan wel. Andere lezing: art. 9 van Richtlijn (EU) 2019/771 geeft ze ook dan.
- **7:21 lid 8**: ook bij vervanging betaalt de verkoper het uitbreken en opnieuw installeren alleen als de zaak volgens haar aard en doel was geïnstalleerd. Andere lezing: naar de letter staat die eis alleen bij herstel.
- **7:23 lid 3**: de dagen waarop de koper door opzet van de verkoper niets kon doen, tellen niet mee, ook niet in de nieuwe termijn na een stuiting.
- **7:26 lid 2**: apart afspreken om meer dan de helft vooruit te betalen mag (7:6 lid 2). Vernietigt de koper een beding over vooruitbetaling in algemene voorwaarden, dan vervalt het helemaal en betaalt hij bij de aflevering. Andere lezing: het blijft tot de helft in stand (3:41).
- **7:39 lid 1 met 6:273**: schade aan de zaak van vóór de verklaring van de verkoper telt niet mee: dat deel is niet meer in dezelfde staat en komt niet terug (7:41). Andere lezing: een kleine kras verandert de staat niet, en dan geldt de zorgplicht al vanaf het tijdstip dat de koper met ontbinding rekening moest houden.
- **7:39 lid 2 en 3**: het evenredige deel gaat in hele delen, naar beneden afgerond. Komt er geen enkel deel uit, dan geldt lid 3: alles terug tegen teruggave van het betaalde. Andere lezing: lid 3 geldt al zodra het deel niet precies uitkomt.
- **7:41**: is een deel van de prijs betaald en kan daarom alleen het geheel terug (7:39 lid 3), dan moet ook het geheel nog in dezelfde staat zijn.
- **7:42 lid 1**: alleen wie de zaak zelf koopt, laat de reclame vervallen, niet wie een aandeel of een bestaand vruchtgebruik koopt. Andere lezing: via 3:96 en 3:98 geldt voor hem hetzelfde. Bij lid 2 telt alleen pand of vruchtgebruik op de zaak zelf.
- **7:44**: de dag van de opslag telt zelf niet mee, en de Algemene termijnenwet geldt voor beide termijnen.
- **7:45**: komen goedkeuring en weigering op dezelfde dag, dan telt de goedkeuring; de regel rekent in dagen.
- **7:50d lid 2 en 3**: ontbreken informatie en formulier allebei, dan telt de langste verlenging.
- **7:50g lid 2**: van een te hoge jaarbetaling is alleen het meerdere onverschuldigd. Andere lezing: de hele afwijkende betaling. De gelijke termijn is naar boven afgerond op een cent; andere lezing: naar beneden.
- **7:50h onder b 2°**: de enkele termijn is die van 7:50d lid 1, gerekend vanaf het beginpunt van de timeshare en zonder de verlengingen van lid 2 en 3. Zij geldt voor beide overeenkomsten, en ook voor het verbod van vooruitbetaling (7:50f). Andere lezing: lid 2 en 3 verlengen ook deze termijn, want 7:50h verklaart heel 7:50d van toepassing.
- **7:50ab lid 1 onder c**: een drager, zoals een dvd, valt onder de titel zonder dat de consument betaalt of gegevens geeft; de tekst vraagt dat niet. Andere lezing: ook dan is een tegenprestatie van onder a of b nodig.
- **7:50ac lid 1**: "onverwijld" is zonder andere afspraak de dag van het sluiten zelf.
- **7:50ag lid 2**: kende de consument het gebrek bij de levering niet en hoefde dat ook niet, dan lopen de twee jaar vanaf de dag waarop dat anders werd.
- **7:50al lid 2**: de consument kan ontbinden vanaf de melding of, als die eerder is, vanaf de wijziging zelf. Andere lezing: pas vanaf de melding.
- **7:50ao lid 2**: de dag waarop de handelaar van de ontbinding hoorde, telt niet mee bij de veertien dagen.
- **7:50ao lid 3**: het lid sluit een vergoeding voor de slechte periode uit, maar geeft de handelaar geen vordering voor de goede. Of hij die via 7:50ai lid 8 aan 6:272 kan ontlenen, zegt de tekst niet; het bedrag is daarom invoer.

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

Op 1 januari 2027, na het herstel, is de proef herhaald met `tools/breek.py --alles` op elk bestand van deze titels, behalve `Overeenkomsten.lean`. Wat de betekenis raakte, heeft daarna een stelling gekregen en is opnieuw geprobeerd.

| Titel | Geprobeerd | Eerst gemist | Nog over | Ongeldig |
|---|---|---|---|---|
| 1 (zonder `AannemingVanWerk.lean`) | 471 | 9 | 6 | 0 |
| 1AA | 104 | 0 | 0 | 0 |
| 1A | 100 | 3 | 2 | 0 |
| 2 | 76 | 2 | 2 | 0 |
| **Samen** | **751** | **14** | **10** | **0** |

De proef bracht één fout aan het licht: ook pand of vruchtgebruik op toonderpapier liet de reclame vervallen, terwijl 7:42 lid 2 over "de zaak" gaat (`art7_42_lid2_alleenDeZaak`). Wat overblijft, verandert de uitkomst niet:

- 7:42 (twee keer): endossement doet er bij een zaak niet toe, alleen bij orderpapier.
- 7:44: er is altijd een laatste dag (`art7_44_altijdEinde`).
- 7:39 lid 1 met 6:276: het voordeel van een onbekwame telt alleen als hij onbekwaam is.
- 7:2 lid 1: of iets een registergoed is, maakt voor het gevolg van een vormgebrek niet uit. 7:3 lid 1: een toekomstig registergoed is nooit bij voorbaat te leveren, wat de andere invoer ook is.
- 7:50e lid 2 onder c: de bepaling over krediet geldt voor elke soort overeenkomst. 7:50g lid 2: gelijke termijnen met "elke" of "een" verschilt alleen bij een schema zonder termijnen, en dan is er niets betaald.
- 7:53 lid 2 en 4: verrekenen kan nooit later dan de dag van voldoen, en het tekort begint pas de dag daarna. 7:54 lid 5: art. 3:235 is in zijn geheel uitgezonderd, dus het lid maakt niet uit.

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

Gekoppeld aan Boek 6: de hoofdelijkheid (6:6, 6:7 lid 2, 6:9 lid 1–2 voor 7:850 lid 3), het verhaal en de bijdrage (6:10, 6:12 en 6:152, voor 7:862, 7:866 en 7:869), de verweren (6:11), de verzuimregels (6:61, 6:81–6:83) en de rente (6:119) voor 7:856 en 7:866. Het verweer van de verjaring hangt aan Boek 3 (3:51 lid 3, de vernietiging). Onderdeel b van 7:862 rekent met 6:154 (`art6_154_geschonden`) en de subrogatie van 6:12.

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

Breekproef op 1 januari 2027, na het herstel: 134 van 142 veranderingen gevangen. De acht gemiste veranderen geen uitkomst: het zijn argumenten die 6:6, 6:10 en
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
- `Krediet.binnenMaanden` voor kort krediet, `Kredietbeschermingsregel.geldt` voor de vraag welke bepaling van afdeling 2 op een krediet van toepassing is, en `Tweetrapsmaking` voor een gift onder ontbindende voorwaarde met een aansluitende.

### Gekozen lezingen in titel 2A tot en met 3

- **7:57 lid 1 onder t**: "Richtlijn" is gelezen als Richtlijn 2008/48/EG, zoals er staat. Andere lezing: sinds 20 november 2026 de overeenkomstige bepalingen van Richtlijn (EU) 2023/2225 (art. 47 daarvan). Voor reclame zou dan art. 8 van die richtlijn gelden.
- **7:58 lid 2 en 3 en 7:75 lid 2**: de drie maanden lopen van datum tot datum, zoals bij "langer is dan drie maanden" in 7:84; na 28 februari eindigen zij op 28 mei. Andere lezing: op 31 mei, zoals bij 7:229 en 7:230a.
- **7:58 lid 3 en 4 en 7:75**: afdeling 2 (maximale rente en verboden bedingen) geldt ook voor rood staan op verzoek en voor een overschrijding, omdat 7:75 zegt dat zij "voorts" geldt. Andere lezing: "uitsluitend" in 7:58 lid 3 en 4 sluit haar uit.
- **7:61 en 7:66 lid 1**: elk onderdeel dat in het contract ontbreekt, houdt de bedenktijd open. Andere lezing: alleen een gebrek dat voor de beslissing van de consument telt.
- **7:62 lid 2 en 7:63 lid 3**: een afspraak over een referentierente verschuift alleen het tijdstip; het bericht moet daarna wel komen, op papier of een andere duurzame drager.
- **7:65 lid 1**: een te lange opzegtermijn telt voor een maand; het beding is niet helemaal weg.
- **7:65 lid 3**: een beding dat de kredietgever ook bij een vaste looptijd het opnemen laat blokkeren, wijkt ten nadele van de consument af (7:73 lid 1). Andere lezing: het lid regelt een vaste looptijd niet, dus dat beding mag.
- **7:66 lid 1 en 3**: de termijnen van veertien en dertig kalenderdagen volgen de Algemene termijnenwet.
- **7:77**: "niet zijn toegelaten" maakt een beding vernietigbaar, omdat de regel alleen de consument beschermt (3:40 lid 2).
- **7:78**: "kan geen volmacht verlenen" maakt de volmacht nietig. Een volmacht verlenen is een eenzijdige handeling, en vernietigbaar is volgens 3:40 lid 2 alleen een meerzijdige. Ook een onherroepelijke volmacht aan een ander is geheel nietig. Andere lezing: alleen de onherroepelijkheid valt weg (3:41).
- **7:80 lid 2 en 7:81 lid 2**: bij precies drie vierde afgelost is het pand op de uitkering weg, maar kan de zaak nog worden opgeëist.
- **7:86 lid 1**: zonder papier of duurzame drager is goederenkrediet nietig (3:39). De wet noemt geen ander gevolg.
- **7:95 lid 1 en 3**: de veertien dagen volgen de Algemene termijnenwet en gelden ook na een herhaalde afgifte. Andere lezing: lid 3 noemt geen termijn, dus dan kan inlossen ook later.
- **7:113 lid 3**: een overeenkomst met dezelfde strekking telt voor de hele afdeling als huurkoop, ook bij een winkelpand, want lid 3 zegt "deze afdeling" en lid 1 en 2 "deze onderafdeling". Andere lezing: alleen bij woonruimte.
- **7:114 lid 1 en 3**: een mondelinge volmacht is nietig (3:39); ontbreekt alleen de notariële akte, dan is de overeenkomst vernietigbaar, omdat lid 3 dat zegt.
- **7:114 lid 6**: de veertien dagen voor het taxatierapport zijn hele dagen; de dag van ontvangst telt niet mee en de akte volgt pas na de veertiende dag. Andere lezing: het kan al op de veertiende dag.
- **7:116 lid 3 en 7:128a lid 1**: "tenzij" slaat op de termijn van twee maanden én op de uitnodiging tot overleg. De ingebrekestelling van 7:116 lid 2 blijft altijd nodig.
- **7:119 lid 1**: a en b staan naast elkaar; een krediet kan onder beide vallen. Een hypotheek op een winkelpand valt eronder als het krediet dient om grond of een gebouw te krijgen of te houden.
- **7:122 lid 5**: de veertien dagen van het bindende aanbod volgen de Algemene termijnenwet, en de kredietgever kan het in die tijd niet herroepen (6:219). Biedt hij een langere termijn, dan geldt die. Daarna vervalt het aanbod. Andere lezing: het bindt dan alleen niet meer, en de consument kan nog binnen een redelijke tijd aanvaarden zolang het niet is herroepen (6:221 lid 1).
- **7:124 lid 3**: de vijf jaar met vaste rente tellen vanaf de dag van sluiten en moeten helemaal om zijn. Wie op 29 februari 2028 tekent, heeft ze pas als de rente ook op 28 februari 2033 nog vaststaat.
- **7:128 lid 2**: de informatie van lid 1 moet periodiek komen, en de nieuwe referentierente en het nieuwe termijnbedrag moeten persoonlijk worden gemeld.
- **7:128aa lid 1**: de aanzegging van de executie (7:128a) leidt de "procedure tot executoriale verkoop" in, dus dan moet passend respijt al zijn geprobeerd. Andere lezing: de procedure begint pas met de bekendmaking van de veiling.
- **7:129e**: de zes weken volgen de Algemene termijnenwet en gelden als een bepaalde termijn: daarna is de lener zonder aanmaning in verzuim (6:83 onder a).
- **7:129f**: moet de lener terugbetalen "wanneer hij daartoe in staat zal zijn", dan is de lening pas opeisbaar op het tijdstip dat de rechter bepaalt. Andere lezing: zodra hij kan betalen.
- **7:137**: een te hoge vergoeding telt voor het maximum; de rest is niet verschuldigd. Of een begonnen maand voor een hele telt, zegt de wet niet; het aantal maanden is invoer.
- **7:180**: de dertig jaar van 4:140 tellen vanaf het overlijden van de schenker, en alleen voor een schenking onder ontbindende voorwaarde met een aansluitende onder opschortende voorwaarde; een losse voorwaardelijke schenking kent geen grens. Andere lezing: vanaf de schenking.
- **7:181 lid 1**: ging een rechtspersoon voor het overlijden op in een andere, dan kan die het aanbod aannemen, zoals bij 4:56 lid 1. Andere lezing: dat kan niet, want 7:181 heeft die zin niet.
- **7:181 lid 2**: de drie uitzonderingen zijn gelezen als die van 4:56 lid 2–4, die bijna gelijk luiden.
- **7:185 lid 1**: het jaar "te rekenen van de dag waarop" loopt tot en met dezelfde datum een jaar later. Andere lezing: de dag zelf telt al mee, dus een dag eerder.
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

Op 1 januari 2027, na het herstel, is de proef herhaald met `tools/breek.py --alles` op elk bestand van deze titels, behalve `Overeenkomsten.lean`, en op `Samenhang/SchenkingEnErfrecht.lean` (bij titel 3). Wat de betekenis raakte, heeft daarna een stelling gekregen en is opnieuw geprobeerd.

| Titel | Geprobeerd | Eerst gemist | Nog over | Ongeldig |
|---|---|---|---|---|
| 2A | 298 | 3 | 3 | 2 |
| 2B | 280 | 6 | 5 | 0 |
| 2C | 11 | 0 | 0 | 0 |
| 2D | 71 | 0 | 0 | 0 |
| 3 | 87 | 4 | 3 | 0 |
| **Samen** | **747** | **13** | **11** | **2** |

Wat overblijft, verandert de uitkomst niet:

- Een einddag die er altijd is: 7:95 lid 1 en 7:122 lid 5.
- Een lijst met precies één onderdeel, zodat "elk" en "een" hetzelfde zijn: 7:70 lid 1.
- Een waarde waar de gebruikte regel niet naar kijkt: wie de bepaling beschermt bij een eenzijdige handeling (7:78, altijd nietig), wat andere pandhouders krijgen (7:80), de koopplicht bij huur als het om een samenstel gaat (7:99), de termijn van drie maanden bij uitzonderingen die daar niet van afhangen (7:119 lid 2), en of er al is herroepen of begonnen voor de vraag óf een uitloving vervalt (7:179 lid 2, twee keer).
- Een grens die een andere voorwaarde al trekt: één kredietgever is al verbonden (7:118 lid 1 onder f).
- Een bewind van de soort "overig" is hoe dan ook niet op te zeggen (7:182 lid 2).

## Boek 7, titel 4: huur

Toestand 9 december 2026 van BWBR0005290. De bestanden staan in `Boek7/`.

| Afdeling | Artikelen | Bestand |
|---|---|---|
| 1 Algemeen | 7:201, 7:202 | `HuurEnPacht.lean` (7:201 lid 1 en 3), `HuurGebreken.lean` |
| 2 Verplichtingen van de verhuurder | 7:203–7:211 | `HuurGebreken.lean` (ook 7:241); 7:206 lid 3 ook in `Woonruimte.lean` |
| 3 Verplichtingen van de huurder | 7:212–7:225 | `HuurHuurder.lean` (ook 7:240 en 7:244) |
| 4 Overgang en einde | 7:226–7:231 | `HuurOvergang.lean` |
| 5 Woonruimte, algemeen | 7:232–7:245 | `Woonruimte.lean`; 7:233 en 7:234 in `Verhuurobject.lean` |
| 5 Huurprijzen | 7:246–7:257 | `Huurprijs.lean` (ook alle verzoeken aan de huurcommissie: `Huurcommissieverzoek`) |
| 5 Servicekosten, waarborgsom, na de huurcommissie | 7:258–7:265 | `Servicekosten.lean` |
| 5 Medehuur en voortzetting | 7:266–7:270b | `Medehuur.lean` (ook 7:307) |
| 5 Opzeggingsgronden | 7:274–7:274g | `HuurOpzeggingsgronden.lean` (ook 7:280 en 7:298) |
| 5 Einde van de huur van woonruimte | 7:271–7:273, 7:275–7:282 | `HuurEindeWoonruimte.lean` (ook 7:306) |
| 6 Bedrijfsruimte | 7:290–7:310 | `HuurBedrijfsruimte.lean`; 7:290 lid 2 in `Verhuurobject.lean`, 7:298 bij de opzeggingsgronden, 7:306 bij het einde van de huur van woonruimte en 7:307 in `Medehuur.lean` |
| 2–5 Wat partijen niet mogen afspreken | 7:209, 7:215 lid 6, 7:226 lid 4, 7:230a lid 9, 7:231 lid 3, 7:240–7:242 | `HuurAfwijken.lean` |

Bedragen zijn in centen, tenzij er euro staat. Open normen (goed huurder, redelijke bezwaren, redelijk voorstel, dringend) zijn invoer. Rechtspraak over huur is niet geraadpleegd.

Deze bestanden verbinden de artikelen over huur:

- [`Samenhang/HuurNaErfpacht.lean`](Samenhang/HuurNaErfpacht.lean): 5:94 lid 4 en 3:217 lid 5 met 7:269 en 7:271–7:277.
- [`Samenhang/RenovatieEnOpzegging.lean`](Samenhang/RenovatieEnOpzegging.lean): opzeggen om te renoveren (7:220 lid 4) met 7:228, 7:232, 7:274, 7:296 en 7:301 (korte huur van een winkel).
- [`Samenhang/HuurNaOverlijden.lean`](Samenhang/HuurNaOverlijden.lean): de huur na het overlijden van de huurder (7:229, 7:268 en 7:268a, en 7:302 bij bedrijfsruimte).

Van de 122 geldende artikelen hebben er 121 een regel. Art. 7:245 niet; het zegt alleen dat de Uitvoeringswet huurprijzen woonruimte nadere regels geeft.

Welke regels over de huurprijs gelden, hangt af van `Huurprijsgeval.regime` (gereguleerd, middelduur, vrije sector of ligplaats) en `Huurprijsbepaling.geldt`. Van de
[Uitvoeringswet huurprijzen woonruimte](../UitvoeringswetHuurprijzenWoonruimte/README.md), de [Wet op de huurtoeslag](../WetOpDeHuurtoeslag/README.md) en de
[Huisvestingswet 2014](../Huisvestingswet2014/README.md) staat alleen in Lean wat hier voor nodig was. Nog niet in Lean, en dus invoer: de maximale huurverhoging, de
liberalisatiegrens, het puntenstelsel, de besluiten over kleine herstellingen (7:240), gebreken (7:241) en servicekosten (7:237 lid 3), en de ministeriële regelingen over verhuiskosten, huurdersgegevens en servicekostenbedragen.

### Om te hergebruiken bij huur

- `Woonhuur.geldt` zegt welke artikelen van afdeling 5 gelden, ook bij gebruik van korte duur en in de eerste negen maanden bij een hospita.
- `huurtermijnNa` voor een termijn die de dag erna begint, `naMaandenVanaf` voor de eerste dag na een termijn die op de dag zelf begint. Zij tellen ook rond een korte maand en een schrikkeldag goed.
- `Renovatieopzegging.mogelijk`, `Huurdersnalatenschap.kanBeeindigen` en `Ontruimingsverzoek.verblijf` voor renovatie, overlijden en blijven zitten na het einde.

### Gekozen lezingen in titel 4

- **Termijnen**: een termijn van hoogstens drie maanden om iets te vragen of te antwoorden, volgt de Algemene termijnenwet en eindigt dus nooit op een zondag. Voor opzegtermijnen geldt dat niet.
- **7:204 lid 2**: door het woord "andere" telt ook een staat van de zaak die aan de huurder is toe te rekenen niet als gebrek. Voor het herstel maakt dat niet uit (`art7_204_lezing`).
- **7:205**: kreeg de huurder de zaak te laat, of werd herstel onmogelijk of te duur terwijl de verhuurder al in verzuim was, dan kan hij nog ontbinden; dat volgt de lezing van 6:265. Andere lezing: alleen zolang het verzuim duurt en herstel nog van de verhuurder te vergen is.
- **7:207 lid 1**: van melding en bekendheid telt de vroegste dag; de dag van het herstel telt niet mee.
- **7:210**: hier is ook een gebrek waarvoor de huurder aansprakelijk is een gebrek, want lid 2 spreekt van de schadeplicht "van een der partijen". Andere lezing: 7:204 lid 2 geldt ook hier, en dan kan na een brand door de huurder niemand op grond van 7:210 ontbinden.
- **7:215 lid 2**: "dan wel" is "of": de verhuurder moet al toestemmen als de verandering de verhuurbaarheid niet schaadt of de waarde niet drukt. Andere lezing: beide eisen.
- **7:215 lid 3**: de hypotheekhouder moet altijd worden opgeroepen, ook als de verhuurder zelf eigenaar is.
- **7:220 lid 3**: gaat de huurder na de kennisgeving niet binnen acht weken naar de rechter, dan staat het vermoeden dat het voorstel redelijk is, vast.
- **7:220 lid 6**: het minimumbedrag volgt de consumentenprijsindex evenredig; welke indexcijfers tellen, zegt het lid niet. "Jaarlijks voor 1 maart" is tussen 1 januari en 1 maart van dat jaar. Andere lezing: een wijziging van december ervoor is ook op tijd.
- **7:226 lid 1**: wat op de dag van de overgang zelf opeisbaar wordt, blijft bij de oude verhuurder ("daarna").
- **7:226 lid 3**: de eis van onmiddellijk verband geldt alleen voor verplichtingen van de verkrijger; rechten gaan volgens lid 1 mee. Andere lezing: een beding zonder dat verband blijft helemaal buiten de overgang, ook de rechten eruit.
- **7:229 lid 2**: de nabestaanden hoeven niet tegen een betaaldag op te zeggen. Andere lezing: bij een kantoor of grond geldt ook de eis van 7:228 lid 2.
- **7:229 lid 2 met 7:268 lid 6**: bij een gewone woning gaat 7:268 lid 6 voor: de erfgenamen kunnen de huur alleen tegen het eind van de eerste maand laten eindigen, en alleen als niemand haar voortzet. Andere lezing: zij kunnen ook met een maand opzeggen zolang de huur loopt. Lid 6 noemt geen opzegtermijn; gekozen is dat het tot en met die laatste dag kan. Andere lezing: ook hier geldt een maand.
- **7:230a lid 1**: de twee maanden beginnen de dag na die waartegen is aangezegd; na 28 februari 2027 lopen zij tot en met 30 april. Andere lezing: van datum tot datum, dus tot en met 28 april. Een verzoek van vóór het einde van de huur is te vroeg. Andere lezing: de wet noemt alleen een laatste dag.
- **7:230a lid 6**: de verlenging telt vanaf het einde van de twee maanden van lid 1. Andere lezing: vanaf het einde van de huur. In die twee maanden en tot de beslissing blijft de huurder niet onrechtmatig, dus geldt 7:225 niet; de wet noemt voor die tijd geen bedrag.
- **7:231 lid 2**: het pand moet op de dag van de ontbinding nog gesloten zijn, op welke grond ook. Andere lezing: ook daarna kan nog worden ontbonden.
- **7:232 lid 2**: een regel van afdeling 5 die alleen een `Verhuurobject` krijgt, gaat ervan uit dat het gebruik niet naar zijn aard kort is.
- **7:232 lid 3**: de negen maanden bij een hospita beginnen op de dag van ingang, en die telt mee. Voor die dag gelden de gewone gronden. Andere lezing: de termijn begint een dag later, zoals de zes maanden van 7:249; of, naar de strekking: voor de ingang is er ook nog geen bescherming.
- **7:232 lid 3 met 7:272 en 7:276**: of de negen maanden nog lopen, wordt gemeten op de dag van de opzegging, ook als de huur pas daarna eindigt. Andere lezing: daarna geldt 7:272 ook voor een eerdere opzegging.
- **7:232 lid 3 met 3:264 lid 5**: in die negen maanden heeft de bank voor het inroepen van het huurbeding geen verlof van de rechter nodig. Andere lezing: wel, want een deel van 7:271 geldt dan al.
- **7:244**: de huurder van een zelfstandige woning mag een deel onderverhuren zonder het voorbehoud van redelijke bezwaren uit 7:221.
- **7:247 en 7:247b**: een dure woning met weinig punten voldoet aan beide omschrijvingen; hier gaat de vrije sector voor.
- **7:248 lid 1**: de twaalf maanden na het beding tellen tot de dag waarop de voorgestelde verhoging ingaat; de brief mag eerder weg. Andere lezing: ook het voorstel moet wachten.
- **7:250 lid 1 en 3**: na twaalf maanden kan een verhoging op elke dag ingaan. Andere lezing: alleen op de jaardag. Na een tijdvak van vierentwintig maanden of meer is het volgende nul maanden.
- **7:252b lid 1**: het inkomen moet zijn gedaald tot de grens die bij de eerdere verhoging hoorde ("dan wel").
- **7:252c onder a**: de laatste stap van een ingroeihuur kan nog ingaan op de eerste dag nadat de afgesproken tijd om is; de aanvangsdag telt mee. Andere lezing: uiterlijk een dag eerder.
- **7:253 lid 2 en 3**: de dag van de herinnering geldt ook als dag van ontvangst. Andere lezing: een verzoek telt pas vanaf de dag waarop de huurder de brief echt kreeg.
- **7:255 lid 1**: het maximum van het puntenstelsel begrenst de verhoging, maar verlaagt een al hogere huur niet.
- **7:260 lid 3**: het formulier is alleen nodig als de verhuurder zelf het verzoek doet.
- **7:261 lid 2 en 7:262 lid 1**: wie al voor de kennisgeving of de verzending naar de rechter ging, is op tijd. Andere lezing, naar de letter: de acht weken beginnen pas daarna.
- **7:267 lid 1 met 3:264 lid 8**: ook wie met instemming van de verhuurder medehuurder werd, is tegenover de bank een huurder.
- **7:267 lid 6**: de vroegere medehuurder mag de eerste acht weken blijven, ook zonder dat hij al een vordering instelde. Een vordering van voordat hij huurder werd, telt niet. Andere lezing, naar de strekking: wel.
- **7:271 lid 2, 7:274 lid 7 onder b en 7:277 lid 2**: "niet eerder dan drie maanden voor" het eind: het eind valt uiterlijk op de laatste dag van de drie maanden die de dag erna beginnen. Andere lezing: van datum tot datum, vooruit vanaf het huwelijk, de brief of de opzegging; 28 februari is dan te vroeg bij een eind op 31 mei.
- **7:271 lid 5**: staat er naast een ongeldige ook een wettelijke grond in de opzegging, dan is zij niet nietig.
- **7:271 lid 6 en 7:293 lid 2**: een opzegtermijn loopt van datum tot datum, dus een maand vanaf 31 januari tot 28 februari. Andere lezing: het moet een volle maand of een vol jaar zijn.
- **7:271 lid 7**: het omzetten naar de eerste goede dag geldt ook voor een huur voor onbepaalde tijd, al noemt het lid alleen lid 1 en niet lid 3. Naar de letter geneest het ook een opzegging die niet aangetekend was.
- **7:271 lid 9**: een wens van een Kamer van voor de overlegging telt niet. Andere lezing, naar de strekking: wel.
- **7:274 lid 1 onder c**: een jongere, student of promovendus hoeft geen andere passende woonruimte te kunnen krijgen zodra zijn contract de woning voor die groep bestemt en zegt dat zij daarna weer naar zo iemand gaat. Andere lezing: ook lid 4 van 7:274c–7:274e moet zijn vervuld.
- **7:274 lid 5 onder a**: renovatie is geen bewoning, dus daarvoor is geen huisvestingsvergunning nodig. Andere lezing: na de renovatie wordt er weer gewoond.
- **7:274 lid 5 onder b en 7:296 lid 2**: een opzegging van voor de kennisgeving van de opvolging wordt ook tegengehouden. Andere lezing: zij ligt niet "binnen drie jaar nadat".
- **7:274 lid 7 onder a**: alleen een eerdere vordering bij de rechter staat in de weg, niet een eerdere opzegging waarmee de huurder instemde. Andere lezing: ook zo'n opzegging telt.
- **7:274 lid 7 onder b**: het huwelijk moet er zijn op de dag van de opzegging. Andere lezing: op de dag van de vordering.
- **7:274 lid 7 onder c**: de twee jaar worden gemeten op de dag van de opzegging, en zijn om na de laatste dag van het tweede jaar. Andere lezingen: op de dag van de vordering; en op de eerste dag van het derde jaar kan het nog.
- **7:274c lid 4**: de vijf jaar moeten om zijn op de dag van de opzegging. Andere lezing: op de dag van de uitspraak.
- **7:274c tot en met 7:274f**: de nieuwe bewoner moet zelf bij de groep van het contract horen; de gelijkstelling van lid 5 geldt alleen voor wat er in het contract staat. Andere lezing: een gelijkgestelde groep volstaat.
- **7:274d tot en met 7:274f lid 4**: "jaarlijks" betekent niet binnen een jaar na het vorige verzoek. Andere lezing: een keer per kalenderjaar of studiejaar.
- **7:300 lid 1 en 2**: wordt tegen het einde van een nieuwe bepaalde tijd niet opgezegd, dan kan het daarna tegen elke dag. Andere lezing: er begint weer zo'n termijn.
- **7:300 lid 3**: na een huur van tien jaar of langer gelden de ruimere gronden van 7:296 lid 3 en 4.
- **7:300 lid 4**: de wachttijd na een afwijzing geldt alleen voor de verhuurder. Andere lezing: ook voor de huurder. Na een afwijzing tegen het einde van de eerste termijn geldt zij niet, omdat de tweede termijn volgt. Andere lezing: die termijn volgt uit de wet en niet uit de overeenkomst, dus de wachttijd geldt.
- **7:301 lid 3**: is voor een nieuwe, afwijkende overeenkomst goedkeuring gevraagd, dan is de huur vanaf die dag niet meer kort en gelden 7:291–7:300. Andere lezing: lid 3 houdt alleen de omzetting van lid 2 tegen.
- **7:303 lid 1**: is de huur op of na de afloop van de afgesproken duur opnieuw vastgesteld, dan geldt daarna de vijf jaar van onder b. Andere lezing: na de afloop kan het telkens opnieuw.
- **7:309 lid 3**: ook sloop van voor de opzegging geeft het vermoeden. Andere lezing: alleen sloop die daarna begint.
- **5:94 lid 4 en 3:217 lid 5**: tijdens de proeftijd bij een hospita is er geen bescherming.

Termijnen die terugtellen, zoals in 7:252 lid 1, 7:257 lid 3, 7:258 en 7:303 lid 2, en het jaar van 7:281 lid 2 lopen van datum tot datum. Rond het einde van een korte maand kan een andere telling een of enkele dagen schelen.

### Breekproef op titel 4

Op 30 december 2026 zijn alle 999 veranderingen geprobeerd die het script kon maken (een getal, teken, voorwaarde of `true`/`false`) in 239 regels. 937 werden meteen gevangen, 62 niet. Na nieuwe stellingen zijn die 62 opnieuw geprobeerd: 47 gevangen, 15 niet. Die 15 veranderen de betekenis niet: gelijkwaardige formules, een leeg tijdvak en voorbeeldconstanten.

Op 1 januari 2027, na het herstel, is de proef herhaald met `tools/breek.py --alles` op elk bestand van titel 4, en op `Samenhang/HuurNaOverlijden.lean` en `Samenhang/RenovatieEnOpzegging.lean`. Wat de betekenis raakte, heeft daarna een stelling gekregen en is opnieuw geprobeerd.

| Bestand | Geprobeerd | Eerst gemist | Nog over | Ongeldig |
|---|---|---|---|---|
| `Verhuurobject.lean` | 10 | 0 | 0 | 0 |
| `HuurGebreken.lean` | 82 | 2 | 1 | 0 |
| `HuurHuurder.lean` | 103 | 3 | 0 | 0 |
| `HuurOvergang.lean` | 142 | 4 | 2 | 0 |
| `HuurAfwijken.lean` | 26 | 0 | 0 | 0 |
| `Woonruimte.lean` | 44 | 1 | 1 | 0 |
| `Huurprijs.lean` | 160 | 4 | 4 | 0 |
| `Servicekosten.lean` | 85 | 2 | 2 | 0 |
| `Medehuur.lean` | 104 | 1 | 1 | 2 |
| `HuurEindeWoonruimte.lean` | 207 | 3 | 1 | 0 |
| `HuurOpzeggingsgronden.lean` | 125 | 0 | 0 | 0 |
| `HuurBedrijfsruimte.lean` | 178 | 3 | 2 | 2 |
| `HuurNaOverlijden.lean` | 11 | 0 | 0 | 0 |
| `RenovatieEnOpzegging.lean` | 14 | 1 | 0 | 0 |
| **Samen** | **1291** | **24** | **14** | **4** |

Wat overblijft, verandert de uitkomst niet:

- Een andere voorwaarde in dezelfde regel eist al dat de dag er is: het verzoek en de herinnering bij 7:253 (twee keer), het samenwonen bij 7:267 lid 3 en de overgang bij 7:309 lid 1.
- Een eerdere tak vangt het geval al: 7:293 lid 1, op het einde van de tweede termijn zelf.
- 7:205: wie op de dag van opeisbaarheid nakomt, schiet niet tekort, dus dan is er ook geen grond om te ontbinden.
- 7:230a lid 1: wat geen zaak is, valt al buiten "overig onroerend". Voor deze termijn en die van 7:253 en 7:267 (`huurtermijnNa`) maakt de eerste dag alleen uit bij een termijn van een paar dagen.
- 7:252b lid 1 (twee keer): onderdeel 1° voegt niets toe aan onderdeel 2° (`art7_252b_onderdeel1`).
- 7:259 lid 2 en 3: een dertiende maand bestaat niet, en `Datum.nr` geeft dan het dagnummer van december.
- De lijst met betaaldagen van 2026 is een voorbeeld, geen regel.

### Zonder regel in Boek 7, titel 1 tot en met 4

- 7:46a–7:46j, 7:48a–7:48g, 7:56 en 7:256: vervallen.
- 7:118 lid 1 onder d, m en o: zij verklaren alleen een woord. De normen die dat woord gebruiken, hebben wel een regel.
- 7:50a onder h en i, 7:50aa onder c, h en l tot en met r, 7:57 lid 1 onder p tot en met t en 7:118 lid 1 onder n, p, q, s en t: begrippen die invoer zijn of naar een andere regeling verwijzen.
- 7:215 lid 5: een andere last dan ongedaan maken heeft in het model geen gevolg.
- 7:245: kondigt alleen nadere regels aan in de Uitvoeringswet huurprijzen woonruimte.
- 7:237 lid 3 en 7:253 lid 1: de regel is er, maar het besluit over servicekosten en de ministeriële regeling over de gegevens van de huurder staan nog niet in Lean.

### Nagekeken in Boek 7, titel 1 tot en met 4

Op 1 januari 2027: elk lid, door een lezer die de regels niet schreef. De herstelde regels zijn daarna een of meer keren door anderen gelezen. Bijna elke fout is hersteld met een stelling die haar vangt. Een streepje betekent dat het aantal niet is geteld.

| Artikelen | Leden | Fout in de eerste lezing | Zonder regel | Belangrijkste |
|---|---|---|---|---|
| steekproef vooraf, twintig artikelen | 59 | 12 | 6 | een last die alleen een bijzondere wet inschrijfbaar maakt, telde niet mee (7:15 lid 2); alleen de verhuurder vergoedde schade door het einde van de huur (7:210 lid 2); ook de huurder moest twee brieven sturen (7:271 lid 4) |
| 7:1–7:50 | – | 5 | 9 | zwijgen verplichtte een bedrijf te betalen voor wat het mocht houden (7:7 lid 1); een weigering vooraf telde pas op de leverdag (7:19a lid 2); een beding bij de koop van een huis kreeg de uitzonderingen van een ander artikel (7:8 en 7:26 lid 4) |
| 7:50a–7:128c | – | 8 | 10 | het verbod van vooruitbetaling stopte eerder dan de bedenktijd (7:50f); met een afspraak over de referentierente hoefde er nooit bericht te komen (7:62, 7:63 en 7:128); krediet met een vaste looptijd was te blokkeren (7:65 lid 3) |
| 7:129–7:231 | – | 9 | 11 | "betaal terug als je kunt" was na opeisen meteen opeisbaar (7:129f); verkoop van erfpacht door de bank liet de huur niet overgaan (7:226 lid 2); na een toegewezen verlenging moest de huurder toch weg (7:230a) |
| 7:232–7:310 | – | 8 | 15 | een herinnering van vóór de ingangsdag maakte van zwijgen instemming (7:253); een hospita kon in de proeftijd naar de rechter (7:272 lid 2); gebruik door familie telde niet als nakomen (7:299 lid 2) |

De artikelen van de steekproef tellen in de andere rijen niet mee. Vijf van haar zes punten zonder regel tellen ook als fout. Een van de acht fouten bij 7:232–7:310 stond in `BEVINDINGEN.md` en niet in een regel. "Zonder regel" telt de meldingen van leden, zinnen of begrippen zonder volledige regel. De meeste kregen er een; wat overblijft, staat onder [Zonder regel in Boek 7](#zonder-regel-in-boek-7-titel-1-tot-en-met-4).

De volgende lezingen vonden nog fouten, waarvan een deel door het herstel zelf. De belangrijkste:

- **Koop**: een derde te goeder trouw was niet beschermd tegen reclame (7:42); een voordeel uit schade van vóór de verklaring telde mee (7:39 lid 1); software op een schijf bij een apparaat viel onder geen van beide titels (7:5a); een zaak die bij de koper weg was, gold als in handen van de derde (7:42); een losse invoer besliste over schade door een onrechtmatige daad, en niet de dag van de daad (7:39 lid 1).
- **Krediet**: een volmacht was ook nietig waar 7:78 niet geldt; een consument zonder bescherming van titel 2A kon toch naar de kredietgever (7:99); de akte van huurkoop kon voor het bindende aanbod komen (7:114 lid 6); na sluiten op 29 februari kwamen de vijf jaar vaste rente een dag te vroeg (7:124 lid 3).
- **Huur, algemeen**: wie de zaak te laat kreeg, kon niet meer ontbinden (7:205); een vakantiehuis viel bij renovatie onder de gronden voor woonruimte, een koper hoefde niet te wachten, en de korte winkelhuur en de studentenwoning volgden de verkeerde gronden (7:220 lid 4); tijdelijke onmogelijkheid vroeg toch verzuim (7:205); de erfgenamen hadden ook bij een gewone woning een half jaar (7:229 lid 2).
- **Woonruimte en bedrijfsruimte**: een vakantiehuis viel bij het einde van de huur onder 7:271 (7:232 lid 2); termijnen rond een korte maand eindigden een of enkele dagen verkeerd (onder meer 7:268, 7:276 en 7:301); een stap van vóór het overlijden telde mee (7:268); een nietige opzegging kreeg toch een dag waartegen zij werkt (7:271); het vermoeden van een smoes gold al voor het jaar om was, en ook na verkoop of een renovatie met de huurder erin (7:276 en 7:299); na een tijdelijke huur die vanzelf was afgelopen, kon de verhuurder nog vorderen (7:272 lid 2).

Ook die zijn hersteld. Rechtspraak en parlementaire stukken zijn niet geraadpleegd.

## Boeken 2, 6, 7 en 10: overige regels en definities

Op 29 december 2026 zijn de artikelen uitgewerkt waar andere regelingen met `vereist` om vroegen, en daarnaast 25 definities. Boek 2 en Boek 6 hebben daarnaast de hieronder beschreven thematische uitwerkingen.

| Bestand | Artikelen | Gebruikt door |
|---|---|---|
| `Boek2/Rechtsvormen.lean` | 2:3, 2:53, 2:64, 2:175 | titel 9 en de Wet op de ondernemingsraden |
| `Boek2/Groep.lean` | 2:24a–2:24d | – |
| `Boek2/VerbodenRechtspersoon.lean` | 2:20 | Wetboek van Strafrecht 140 en 184a |
| `Boek2/Jaarrekening.lean` | 2:360–2:362, 2:392, 2:393, 2:396–2:398, 2:405 | Awb, Gemeentewet, Provinciewet, Waterschapswet, Wet RO, Wet op de ondernemingsraden |
| `Boek6/Verbintenissen.lean` | 6:1–6:14 | 3:322, 6:60, 6:127, 7:175 en 7:186 |
| `Boek6/VoorwaardenEnKeuze.lean` | 6:15–6:29 | 3:38, 3:120–3:124, 3:170, 6:203 en 6:275 |
| `Boek6/Nakoming.lean` | 6:30–6:51 | 6:25, 6:52, 6:55, 6:73 en 6:203 |
| `Boek6/OnverschuldigdeBetaling.lean` | 6:203–6:211 | 3:84, 3:120–3:124, 6:162 en 6:276 |
| `Boek6/Tekortkoming.lean` | 6:64, 6:74–6:90 | Awb 4:97, Besluit vergoeding incassokosten 1, 3:84, 3:248, 3:268 en 6:212 |
| `Boek6/Schuldeisersverzuim.lean` | 6:52–6:63 en 6:262–6:264 | `Tekortkoming.lean` |
| `Boek6/Boetebeding.lean` | 6:91–6:94 | – |
| `Boek6/Inbewaringstelling.lean` | 6:65–6:73 | 3:307, 6:60–6:63 en 6:119 |
| `Boek6/Verrijking.lean` | 6:212 | 6:78 en 6:273 |
| `Boek6/Ontbinding.lean` | 6:265–6:279 | 3:120–3:124, 3:311, 3:316–3:322, 6:78, 6:84, 6:119 en 6:162 |
| `Boek6/AanbodEnAanvaarding.lean` | 6:213 lid 2, 6:214–6:227, 6:228–6:230 | 3:37, 3:52, 3:54 en Boek 3, titel 2 |
| `Boek6/ElektronischContracteren.lean` | 6:227a lid 2, 6:227b en 6:227c | 3:15d, 6:227a lid 1 en 6:231 |
| `Boek6/ElektronischeVorm.lean` | 6:227a lid 1 | 1:15, 3:258, 6:267 |
| `Boek6/WettelijkeRente.lean` | 6:119, 6:119a, 6:120 lid 1, 6:125 | Awb 4:98 |
| `Boek6/Verrekening.lean` | 6:127, 6:129 lid 1 en 2 | Awb 4:93 |
| `Boek6/SchadeVanNaasten.lean` | 6:107, 6:108 | Wetboek van Strafvordering 51f |
| `Boek6/Mededinging.lean` | 6:193k | Wetboek van Burgerlijke Rechtsvordering 161a |
| `Boek6/Overeenkomst.lean` | 6:193a, 6:213, 6:230g, 6:261 | – |
| `Boek7/Overeenkomsten.lean` | 7:1, 7:5, 7:129, 7:175, 7:186, 7:400, 7:610, 7:690 | titel 2C en 3, Grondwet 19, Wet op de ondernemingsraden 1 |
| `Boek7/Verhuurobject.lean` | 7:233, 7:234, 7:290 | – |
| `Boek7/ZiekteEnOntslag.lean` | 7:658a | Arbeidsomstandighedenwet 4 |
| `Boek7/DringendeReden.lean` | 7:677 lid 1, 7:678, 7:679 | Wiv 2017 34 en 103, Wet Nationale ombudsman 11 |
| `Boek10/Partnerschap.lean` | 10:61, 10:62 | Rijkswet op het Nederlanderschap 1 |
| `Boek10/Adoptie.lean` | 10:108, 10:109, 10:111 | Rijkswet op het Nederlanderschap 5b |
| `Boek10/Corporatie.lean` | 10:122 | Wetboek van Strafrecht 140 |

Bij art. 6:52 blijft het oordeel over voldoende samenhang invoer. De voorbeelden van lid 2 zijn daarbij geen dwingende criteria.
Bij art. 6:67 worden wettelijke consignatie en de plaats en het beroep van de bewaarder meegegeven. De overige regels over
gerechtelijke bewaring zijn hier nog niet uitgewerkt. Art. 6:90 laat na een noodverkoop de hele vordering tot schadevergoeding bestaan, ook die over een vertraging die al voorbij is.
De rangschikking uit art. 6:43 laat een eventuele afrondingsrest bij evenredige toerekening afzonderlijk zien.
Bij 6:278 werken bijbetalingen met positieve oorspronkelijke waarden en ronden ze naar boven af op hele centen.
Of een termijn redelijk is, een tekortkoming ernstig genoeg of klagen op tijd, is invoer. Rechtspraak over deze artikelen is niet geraadpleegd.

`Samenhang/VerzuimEnUitwinning.lean` verbindt het verzuim met de verkoop van pand en hypotheek. [`Scenarios/KeukenKomtNiet.lean`](Scenarios/KeukenKomtNiet.lean) volgt een koper van streefdatum tot ontbinding.
[`Samenhang/HoofdelijkeBestuurders.lean`](Samenhang/HoofdelijkeBestuurders.lean) verbindt art. 2:11 met het recht op
nakoming voor het geheel uit art. 6:7.

Vaak is maar een deel van het artikel uitgewerkt; welke leden, zegt het bestand. Welke begrippen van Boek 6 geen eigen regel hebben, staat onder [Zonder regel in Boek 6](#zonder-regel-in-boek-6).

### Gekozen lezingen in deze boeken

- **2:360 lid 3, 2:396 en 2:397**: een grens werkt pas na twee jaar op rij, in beide richtingen. In de eerste twee boekjaren telt de eerste balansdatum (2:398 lid 1). Groepscijfers (2:396 lid 2) zijn al
  meegeteld met de in 2:408 geregelde uitzondering.
- **2:405**: het model van de gewone consolidatie verlangt alle in aanmerking komende maatschappijen. Art. 2:407 en 2:408 bepalen wanneer gegevens of consolidatie achterwege mogen blijven.
- **6:61**: verzuim dat vóór of tijdens het verzuim van de schuldeiser begon, herleeft daarna niet; daarvoor is een nieuwe grond nodig. Loopt de termijn van een eerdere aanmaning pas op de laatste dag daarvan of later af, dan geeft zij wel verzuim. Andere lezing: het verzuim herleeft.
- **6:68**: neemt de schuldenaar het gestorte geld terug, dan begint een nieuw tijdvak van rente, zonder rente op de eerdere rente.
- **6:74 lid 2**: voor schade die ook herstel niet meer wegneemt, is geen verzuim nodig; voor herstelbare schade wel.
- **6:80**: is het tekort duidelijk voordat de prestatie opeisbaar is, dan is voor schadevergoeding, omzetting en ontbinding geen verzuim nodig, ook daarna niet. Onder a valt ook wie zeker te laat zal zijn. Blijkt het pas op of na de leverdatum, dan is gewoon verzuim nodig. Zolang de schuldeiser in verzuim is, gelden deze gevolgen niet; eindigt zijn verzuim vóór de leverdatum, dan gelden zij daarna weer, anders is de grond uitgewerkt (6:61). Voor vertragingsschade telt 6:80 vanaf de oorspronkelijke leverdatum als verzuim (lid 2); voor 6:84 is echt verzuim nodig.
- **6:81**: het verzuim begint op de dag na de laatste dag van de termijn. Op de dag van nakoming is het voorbij, zodat die dag niet meetelt voor de rente. Voor schadevergoeding, boete en ontbinding is ook één dag te laat te laat.
- **6:82**: een aanmaning met een te korte termijn geeft geen verzuim. De wet zegt dat niet uitdrukkelijk; wat de rechtspraak ervan maakt, is niet nagegaan. Een aanmaning mag vóór de leverdatum komen, maar een termijn die vóór die dag afloopt, telt niet. Andere lezing: zo'n termijn telt vanaf de leverdatum.
- **6:82 lid 2 en 6:83 onder c**: begint het verzuim door een brief of mededeling op de dag waarop ook wordt geleverd, dan is er te laat geleverd. Andere lezing: kwam de levering eerder op die dag, dan niet.
- **6:87**: na een werkende omzettingsbrief blijft de vervangende schadevergoeding verschuldigd, ook als de zaak daarna door overmacht verloren gaat. De boete en de borgtocht (7:854) rekenen nog niet met zo'n brief.
- **6:88 lid 1**: na een te korte keuzetermijn verliest de schuldeiser niets.
- **6:88 lid 2**: wie de keuzetermijn liet verlopen, krijgt zijn rechten niet terug door alsnog nakoming te vragen, behalve bij een geldschuld. Zolang de termijn voor de gevraagde nakoming loopt, kan de schuldeiser niet ontbinden ("wederom").
- **6:89**: zonder tijdig protest vervallen schadevergoeding en boete wegens het gebrek, maar niet die wegens te late levering.
- **6:93**: een onherstelbaar gebrek dat geen schade gaf, geeft zonder verzuim geen boete.
- **6:94 lid 1**: is de boete naast de schadevergoeding bedongen, dan telt die vergoeding mee voor de ondergrens; de rechter kan de boete dan tot nihil matigen.
- **6:94 lid 2**: de rechter vult een boete aan tot hoogstens de schade.
- **6:119**: rente over een deel van een jaar gaat naar het aantal dagen van dat verzuimjaar. De rentevoeten zelf staan in een algemene maatregel van bestuur en zijn invoer.
- **6:119a lid 2 onder b en c**: staat de ontvangst van de factuur niet vast, dan telt de prestatie, ook als een keuring is bedongen.
- **6:265**: te late nakoming neemt het recht om te ontbinden niet weg; of de vertraging zwaar genoeg is, is invoer. Andere lezing: lid 2 vraagt verzuim op de dag van ontbinden. Is een deel onmogelijk, dan geeft dat alleen geen recht om de rest of het geheel te ontbinden.
- **6:266**: beslissend is of de schuldeiser in verzuim was op de dag waarop nakomen blijvend of tijdelijk onmogelijk werd, net als bij 6:64. Andere lezing: het verbod vervalt als zijn verzuim voorbij is.
- **6:269**: een aanbod tot nakoming op de dag van de vordering zelf is nog op tijd.
- **6:269 en 6:271**: op de dag van de ontbinding zelf gelden de verbintenissen nog.
- **6:270**: bij gelijke delen, of bij een gebrek naar delen van de waarde, naar boven afgerond op hele centen. De niet geleverde delen vallen het eerst weg.
- **6:273 en 6:274**: wie te kwader trouw ontving, is na de ontbinding ook voor 6:84 vanaf de ontvangst in verzuim en draagt dus het risico van brand. Andere lezing: 6:274 gaat alleen over de vertraging, zoals de rente.
- **6:273 met 6:78 en 6:84**: is het verlies toe te rekenen maar gaat de schade er volgens 6:84 af, dan betaalt de ontvanger alleen de rest en houdt hij zijn voordeel. Andere lezing: hij geeft ten minste het voordeel af.
- **6:279 lid 3**: alleen de eigen grond van lid 2 en alle overige partijen samen zijn uitgewerkt. "In ieder geval" laat andere gevallen open.
- **10:108 en 10:109**: woonden de ouders in Nederland, dan geldt alleen 10:109. Naar de letter past ook 10:108 lid 1 onder b, maar dan zou erkenning in Nederland afhangen van erkenning in Nederland.

## Boek 7, titel 5: pacht (art. 7:311 tot en met 7:399e)

Alle geldende artikelen hebben een regel. 7:334 en 7:375 zijn vervallen.

| Afdeling | Artikelen | Bestand |
|---|---|---|
| 1 en 2 Algemeen en vorm | 7:311–7:317 | `HuurEnPacht.lean` (7:311, 7:312), `PachtAlgemeen.lean`; 7:317 in `PachtGoedkeuring.lean` |
| 3 Goedkeuring door de grondkamer | 7:318–7:324 | `PachtGoedkeuring.lean` |
| 4 Duur | 7:325, 7:326 | `PachtDuur.lean` |
| 5 Pachtprijs | 7:327–7:335 | `PachtPrijs.lean` |
| 6 Verplichtingen van de verpachter | 7:336–7:345, en 7:351 | `PachtVerpachter.lean` |
| 7 en 8 Verplichtingen van de pachter, en een nieuwe verpachter | 7:346–7:362 | `PachtPachter.lean` |
| 9 en 10 Opvolging en einde | 7:363–7:377 | `PachtEinde.lean` |
| 11 Voorkeursrecht | 7:378–7:384 | `PachtVoorkeur.lean` |
| 12 Bijzondere pacht | 7:385–7:394 en 7:398; 7:395–7:397 | `PachtBijzonder.lean`, `PachtLosLand.lean` |
| 13 en 14 Dwingend recht en bijzondere bepalingen | 7:399–7:399e | `PachtBijzonder.lean` |

**Los land (7:395 tot en met 7:397).** `Pachtregime` zegt welke bepalingen niet gelden voor een klein perceel, voor een- of tweejarige teelt en voor pacht waarvoor partijen 7:397 kozen. Elke regel uit een artikel
dat kan zijn uitgesloten, vraagt dat regime; een stelling met de naam `…_losLand` zet gewone pacht en de uitzonderingen naast elkaar. `Loslandpacht.regime` leidt het af uit de feiten.

De gekozen lezingen staan met de andere lezing in de kop van elk bestand.

Wat ontbreekt: de Uitvoeringswet grondkamers (BWBR0021912; in de bron-map, niet in Lean) en de maatregelen van bestuur van 7:327 lid 1, 7:393 lid 3 en 7:397 lid 4 (niet gezocht). De besluiten van de grondkamers zijn invoer. Bij 7:329
verwijst een `vereist` naar art. 12.3 en 13.9 van de Omgevingswet, en bij 7:381 lid 3 naar art. 3.1 en 9.1 daarvan.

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

**7:317 tot en met 7:345 opnieuw, 7:338, en 7:346 tot en met 7:399e, op 31 december 2026.** Elk lid is gelezen door een agent die de regels niet schreef, en de herstelde regels daarna door een andere. Echte fouten, telkens hersteld met een
stelling die haar had gevangen:

- **7:395–7:397 en de oudere regels** (2): de machtiging van 7:396 lid 4 eiste een registratie die dan nog niet kan bestaan, en een duur of periode die op 29 februari begint, was een dag te kort (7:325, 7:327 lid 3, 7:333).
- **7:346–7:377** (8): 7:366 lid 3 vroeg niet of de aangewezene erfgenaam is; een nietige opzegging beëindigde de pacht, en verzet gold ook waar 7:369 is uitgesloten (7:368, 7:369); 7:322 hield een opzegging niet overal tegen (tweede lezing);
  7:373 gold na een ontbinding niet onder 7:396 en 7:397 (7:377 lid 9); en bij de schadeloosstelling van 7:377 ontbraken het regime, "of geldt" (lid 4) en de grens "langer dan" (lid 5).
- **7:378–7:399e** (8): bij 7:384 betaalde ook een buitenstaander die doorverkocht; 7:378 kende de duur van 7:390 en 7:313 lid 3 niet; bij 7:391 lid 2 telde de billijkheid maar bij één grond, en daarna nog niet vanzelf (tweede lezing); een zakelijk recht van
  25 jaar en een dag viel onder 7:399d; 7:329 en 7:399a spraken elkaar tegen bij een klein perceel; een maand voor 28 februari was 31 januari (7:382, tweede lezing); 7:387 lid 3 beschreef een uitkomst die niet kon (tweede lezing).

Een slotlezing van het laatste herstel vond nog twee fouten, ook hersteld: de zes maanden van 7:385 onder b eindigden soms te vroeg, en een niet ingezonden pacht waarvan de afgesproken duur voorbij was, gaf geen schadeloosstelling (7:377 lid 7). Een andere lezer vond in dat herstel geen fout.

Alleen in een docstring, zonder eigen regel: dat de pachter bij 7:354 lid 1 zijn andere aanspraken houdt, en de plichten tot mededeling in 7:396 lid 3 en 7:397 lid 4.

Breekproef op de tien pachtbestanden: 1205 van 1344 veranderingen gevangen, en daarna elf van de gemiste met nieuwe stellingen. Van de rest is het grootste deel een artikel- of lidnummer in een vraag aan het `Pachtregime`, waar het buurnummer in elk
regime net zo is uitgesloten; de andere zijn voorbeelddata en waarden die geen uitkomst veranderen. Bij zulke nummers bewijst de proef dus niet dat het juiste artikel er staat; dat hebben de lezers gecontroleerd.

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
- **7:412**: de termijn begint de dag na het einde van de bemoeiingen en duurt vijf jaar; de laatste dag is dezelfde datum vijf jaar later, met de schrikkeldag erbij als de termijn na 28 februari begint (`Verjaringstermijn` met `dagZelfTeltMee := false`, de gewone telling van Boek 3).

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

[`Algemeen.lean`](Boek10/Algemeen.lean) werkt 10:1–10:17 uit; elk lid heeft een regel. De titel levert de begrippen voor de rest van het boek: `Staat` (het recht van een staat is zijn naam), `Rechtskeuze`,
`Nationaliteiten`, `PersoonlijkRecht`, `BijzonderDwingend` en `Vormfeiten`.

**Verdragen en verordeningen**

- **Rome I** (Verordening (EG) nr. 593/2008, `Europa/VerordeningRomeI`): `vereist` bij 10:11 lid 2. Of het beroep volgens art. 13 is toegelaten, is invoer tot Rome I regels heeft (ADR 0005).
- **Vreemdelingenwet 2000**: art. 1, 28 en 45c via `Verblijf`, `Vergunningsoort` en `asielvergunning`. Art. 33 is vervallen; zie `Verwijzingen.lean`.

**Gekozen lezingen**

- **10:4**: de voorvraag is alleen zelfstandig als de andere vraag aan vreemd recht is onderworpen (`art10_4_nederlands`).
- **10:6 en 10:7 lid 2**: "voor zover" gaat per bepaling of per punt; de rest van het aangewezen recht blijft gelden. Wat er bij 10:6 voor in de plaats komt, zegt de wet niet (`none`).
- **10:11 lid 1**: de nauwste band telt alleen met een staat waarvan hij de nationaliteit heeft.
- **10:12**: lid 2 komt naast lid 1. Bij een vertegenwoordiger telt alleen waar hij is of woont, voor beide leden.
- **10:13**: voor de rest van het bewijs zegt het artikel niets.
- **10:15 lid 2**: bij de gewone verblijfplaats noemt de wet alleen stelsels per categorie personen, niet per gebied.
- **10:17 lid 1**: de status moet gelden op de dag waarvoor de persoonlijke staat wordt beoordeeld. Andere lezing: "is verleend" telt ook na intrekking.

**Nagekeken** op 31 december 2026: elk lid van 10:1–10:17, door een lezer die de regels niet schreef, en de herstelde regels daarna door een tweede. 11 fouten hersteld, elk met een stelling: 10:6 (ook Nederlands recht
viel weg), 10:7 lid 2 (alles viel weg in plaats van "voor zover"), 10:7 lid 3 (waar de rechter rekening mee houdt), 10:8 lid 1 (ook een regel die niet op een nauwe band berust), 10:9 (de betrokken staat en de twee
schendingen), 10:11 lid 1 (een staat buiten zijn nationaliteiten), 10:11 lid 2 (partij bij de handeling), 10:12 lid 3 (gold niet voor lid 2), 10:15 lid 2 (ook stelsels per gebied), 10:16 en 10:17 lid 2 (elk recht werd
geëerbiedigd), en 10:17 lid 1 (Nederlanders, ingetrokken en onbestaanbare vergunningen telden mee).

Breekproef: 52 veranderingen, 50 gevangen. De overige 2 veranderen de betekenis niet.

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

[`Naam.lean`](Boek10/Naam.lean) werkt 10:18–10:26 uit. 10:18 heeft geen norm: het zegt alleen dat de titel mede uitvoering geeft aan het Verdrag van München. De lezingen staan in de kop van het bestand, met de andere
erbij.

**Andere regelingen**

- **Verdrag van München** (5 september 1980, Trb. 1981, 72): niet in Lean. `naamrecht` laat een bindende regeling wel voorgaan (10:1), met haar uitkomst als invoer.
- **Rijkswet op het Nederlanderschap**: art. 6 lid 6 en 12, gekoppeld aan 10:22 lid 2.
- **Wet op de rechtsbijstand**: `vereist` bij de kosteloze behandeling van 10:23 lid 2. De wet noemt geen artikel, en die wet heeft in Lean nog geen regels.
- **Boek 1**: 1:5 (`Naamgeval.keuzeToegestaan`, `Naamsituatie.naam`), 1:24 lid 1 en 1:233.

**Open**: 10:25 zegt niet of 1:5 lid 8 (alleen kiezen voor het eerste kind) ook daar geldt; de uitkomst verschilt (`art10_25_volgendKind`).

**Nagekeken** op 31 december 2026: elk lid van 10:18–10:26, ook het eerder herstelde 10:25, door een lezer die de regels niet schreef, en de herstelde regels daarna door een tweede. 16 fouten hersteld, elk met een
stelling: 10:19 lid 1 (staatlozen), 10:21 (de naam die hij voert), 10:22 lid 1 (een nieuwe Nederlander kon onder vreemd recht vallen), 10:22 lid 2 (art. 12 RWN was maar half verwerkt; mogen kiezen telde als
gekozen), 10:23 lid 1 (welke officier van justitie), 10:23 lid 2 (ook als het recht al Nederlands was; de kosteloze behandeling), 10:24 lid 1 (de voorwaarden aan de akte waren één Bool), 10:25 lid 1 (een verklaring
van vóór de gebeurtenis telde als "binnen twee jaar na"; onder a de betrekking tot de erkenner; onder b de verkrijging door optie en "ter gelegenheid van"; onder d "voor de geboorte"), 10:25 lid 3 ("zal
verkrijgen") en 10:26 (de voornamen; de latere vermelding verving de akte).

Breekproef: 85 veranderingen, 84 gevangen. De overige verandert de betekenis niet.

## Boek 7, titel 7, afdeling 5: geneeskundige behandeling (art. 7:446 tot en met 7:468)

| Onderwerp | Artikelen | Bestand |
|---|---|---|
| De overeenkomst, minderjarigen, opzeggen, loon, ziekenhuis, handelen zonder overeenkomst, dwingend recht | 7:446, 7:447, 7:460–7:464, 7:468 | `Boek7/Behandeling.lean` |
| Informatie, toestemming en vertegenwoordiging | 7:448–7:451, 7:465, 7:466 | `Boek7/BehandelingToestemming.lean` |
| Goede zorg, dossier, geheim, onderzoek | 7:452–7:459, 7:467 | `Boek7/BehandelingDossier.lean` |

Alle artikelen hebben een regel. Gekoppeld aan opdracht (7:401, 7:405, 7:408), minderjarigheid en bekwaamheid (1:233, 1:234), onderhoud (1:404), curatele en mentorschap (1:381, 1:453), tekortkoming (6:74) en vernietigbaarheid (3:40).
De Arbeidsomstandighedenwet (art. 14) gebruikt het geheim en de eerste kennisneming.

Wat ontbreekt: de Wet kwaliteit, klachten en geschillen zorg (BWBR0037173), de Wet langdurige zorg (BWBR0035917) en de Wet afbreking zwangerschap (BWBR0003396) hebben geen map in Lean. Wat 7:453 en 7:458a van de eerste gebruiken (art. 1
"nabestaande" en 2a lid 1 en 2), is gelezen en staat in `BehandelingDossier.lean`. De Algemene verordening gegevensbescherming is niet vergeleken met 7:454 tot en met 7:458.

### Nagekeken

Op 31 december 2026, 7:446 tot en met 7:468, elk lid, door een agent die de regels niet schreef; de herstelde regels daarna door een andere. Vijf echte fouten in de regels, elk hersteld met een stelling: veronderstelde toestemming telde niet als er geen
vertegenwoordiger is (7:466 lid 2); elke vertegenwoordiger mocht inlichtingen krijgen en meekijken, ook als zijn toestemming niet nodig is (7:457 lid 3 en 7:459 lid 3); 7:464 lid 1 begrensde ook wat rechtstreeks geldt; bij een keuring ontbrak de plicht om
gegevens weg te gooien (7:464 lid 2 onder a); en 7:447 lid 2 gold ook voor optreden in rechte. De tweede lezing vond alleen fouten in docstrings en verwijzingen naar lezingen.

Breekproef: 283 van 297 veranderingen gevangen. De rest wijzigt een voorbeelddatum, of een getal dat geen uitkomst verandert.

## Boek 7A: maatschap, bruikleen, altijddurende rente, spel en slotbepalingen

Bron: BWBR0006000, toestand 1 juli 2025. Alle 47 geldende artikelen hebben een regel. De bestanden staan in `Boek7A/`.

| Artikelen | Bestand | Gekoppeld aan |
| --- | --- | --- |
| 7A:1655-1672 | `Maatschap.lean` | koop (7:17), huur (7:201) |
| 7A:1673-1678 | `MaatschapBeheer.lean` | opzegging van opdracht (7:408) |
| 7A:1679-1682 | `MaatschapDerden.lean` | 6:6 en 6:7, 7:407 lid 2 |
| 7A:1683-1688 | `MaatschapEinde.lean` | 3:52, 6:265, 6:277 |
| 7A:1777 | `../Boek7/HuurEnPacht.lean` | huur en pacht |
| 7A:1778-1790 | `Bruikleen.lean` | 4:13 (echtgenoot), 6:6, 6:75 |
| 7A:1807-1810 | `Rente.lean` | Algemene termijnenwet |
| 7A:1825-1828 | `SpelEnWeddenschap.lean` | [Wet op de kansspelen](../WetOpDeKansspelen/README.md) |
| 7A:2031 | `Slotbepalingen.lean` | Algemene termijnenwet; 3:252 en titel 10 van Boek 7 |

**Gevolg van 7A:2031.** Dat artikel zet de Algemene termijnenwet opzij voor 1:280 onder b, 1:281 lid 2, 3:252 en titel 10 van Boek 7, behalve 7:686a lid 4. Tot 2 januari 2027 verlengden wij de termijnen van 3:252, 7:616e lid 2, 7:638 lid 2, 7:655 lid 3 en 10, 7:670b, 7:671 en 7:671a toch. Dat is hersteld.

Leeskeuzes:

- **7A:1662 lid 2**: de artikelen 1584-1623 zijn vervallen; wij lezen titel 4 van Boek 7.
- **7A:1665**: het deel van de maatschap is naar beneden afgerond op hele centen.
- **7A:1674**: verzet van een medebeheerder stuit de handeling niet; 1676 geldt alleen zonder bedingen.
- **7A:1781 lid 2**: een afgesproken gebruik vervangt het gebruik naar de aard.
- **7A:1808 lid 2**: een te lang beding werkt tot het maximum (3:41). Andere lezing: het is geheel nietig.

Wat ontbreekt: de vennootschap onder firma en de commanditaire vennootschap staan in het Wetboek van Koophandel, dat niet in Lean staat. Nagekeken door een ander dan de schrijver en met een breekproef is dit nog niet.

## Boek 7, titel 7A: pakketreis en gekoppeld reisarrangement (art. 7:500 tot en met 7:513d)

| Onderwerp | Artikelen | Bestand |
|---|---|---|
| Begrippen, toepassingsgebied, informatie vooraf, het contract, bewijslast | 7:500–7:505 | `Boek7/Pakketreis.lean` |
| Overdragen, prijs en inhoud wijzigen, beëindigen vóór de reis | 7:506–7:509 | `Boek7/PakketreisWijziging.lean` |
| Uitvoering, prijsverlaging en schade, bijstand, insolventie, gekoppeld arrangement, dwingend recht | 7:510–7:513d | `Boek7/PakketreisUitvoering.lean` |

Alle artikelen hebben een regel. Alleen 7:500 onder q (de vindplaats van de richtlijn) heeft er geen. `Reiscombinatie.artikelGeldt` zegt welk artikel voor welke reis geldt, ook bij een gekoppeld arrangement waarvan de voorschriften niet zijn
nageleefd (7:513b lid 4); de regel voor dwingend recht (7:513d) leest die tabel uit. Gekoppeld aan minderjarigheid (1:233), verjaring (3:310), contractsoverneming (6:159), hoofdelijkheid (6:6, 6:7), overmacht (6:75), ontbinding (6:270, 6:271) en de
consumentenregels (6:193d, 6:230g, 6:230h, 6:230n, 6:230o). De gekozen lezingen staan met de andere lezing in de kop van elk bestand.

Wat ontbreekt: Richtlijn (EU) 2015/2302 (ook haar formulieren) en de Verordeningen 2018/858, 524/2013, 1107/2006, 261/2004, 2021/782, 392/2009, 1177/2010 en 181/2011 hebben geen map in Lean. Wat zij beslissen, is invoer.

### Nagekeken

Op 1 januari 2027, elk lid, door een agent die de regels niet schreef; de herstelde regels daarna drie keer door anderen. Twaalf echte fouten, elk hersteld met een stelling. De belangrijkste: een los geboekte excursie nam de reiziger zijn
pakketreis af (7:500 onder b) of telde mee bij een gekoppeld arrangement (7:513b lid 4); een huurfiets was nooit een reisdienst (7:500 onder a); bij een huurauto of hut hoefde niets over het vervoer of de accommodatie te worden gezegd (7:502 lid 1);
een eerdere verlaging maakte van een verhoging van 13% een van 8% (7:507 lid 3); een lage standaardvergoeding viel weg in het nadeel van de reiziger (7:509 lid 2); en bij insolventie ging het genoten deel van het betaalde af in plaats van naar
evenredigheid (7:513b lid 1).

Breekproef: 286 van 290 veranderingen gevangen in `Pakketreis.lean` (daarna nog twee) en 341 van 346 in de andere twee bestanden. De rest verandert de uitkomst niet.

## Boek 7, titel 7B: betalingstransactie (art. 7:514 tot en met 7:551)

| Onderwerp | Artikelen | Bestand |
|---|---|---|
| Begrippen, werkdag, toepassingsgebied, raamovereenkomst, kosten, kleine bedragen, elektronisch geld | 7:514–7:521b | `Boek7/Betaaldienst.lean` |
| Instemmen, saldovraag, blokkeren, bewijs, niet-toegestane betalingen, terugbetaling | 7:522–7:531 | `Boek7/BetalingToestaan.lean` |
| Ontvangst, weigeren, herroepen, uitvoeringstermijn, valutadatum | 7:532–7:541 | `Boek7/BetalingUitvoering.lean` |
| Verkeerd rekeningnummer, mislukte betalingen, verhaal, overmacht, afwijken | 7:542–7:551 | `Boek7/BetalingAansprakelijkheid.lean` |

Alle artikelen hebben een regel. Zonder eigen regel zijn alleen 7:514 onder r (de vindplaats van de richtlijn) en onder ma (elektronischgeldinstelling: een `vereist` op de Wft). `Titelafwijking.gevolg` is de tabel van 7:550: per bepaling en soort
klant of een nadelig beding geldig is, met wat de titel zelf toelaat (`Titelgrond`). Een werkdag is de dag waarop die betaaldienstverlener open is; `.werkdagenNa` telt ermee en een stelling vergelijkt haar met de Algemene termijnenwet.
Gekoppeld aan volmacht (3:61), ontvangst (3:37), termijnen (Boek 3), tekortkoming, overmacht en schade (6:74, 6:75, 6:95, 6:98, 6:101), klagen (6:89), rente (6:119), verhaal (6:10, 6:12), onverschuldigde betaling (6:203), betaling door
overmaking (6:114), de zwarte en grijze lijst (6:236, 6:237) en opzegging van opdracht (7:408). De gekozen lezingen staan met de andere lezing in de kop van elk bestand.

Wat ontbreekt: Richtlijn (EU) 2015/2366, Richtlijn 2013/36/EU en de Verordeningen 2015/751 en 260/2012 hebben geen map in Lean. De Wet op het financieel toezicht heeft er een, maar zonder regels over 1:1, 1:5a, 2:3d, 4:17 en 4:22; die
staan als `vereist`. De maatregel van bestuur bij 4:22 Wft is niet uitgewerkt. Of er een maatregel bij 7:540 is, is niet gezocht.

### Nagekeken

Op 1 januari 2027, elk lid, door een agent die de regels niet schreef; de herstelde regels daarna door anderen. Twaalf echte fouten, elk hersteld met een stelling. De belangrijkste: de afspraak voor kleine bedragen zette heel 7:517 opzij in
plaats van alleen de wijze van voorstellen; kosten mochten ook bij een onterechte weigering (7:533 lid 3); de begunstigde kon andermans overschrijving herroepen (7:534 lid 5); een afspraak van de betaler bond ook de begunstigde (7:538); verhaal
op de betaalinitiatiedienst kon ook bij een toegestane betaling (7:528 lid 5); en de valutadatum van 7:544 lid 2 verviel bij overmacht.

Breekproef (gevangen van getoetst; daarna zijn alleen gewijzigde definities opnieuw geprobeerd): `Betaaldienst.lean` 378 van 380, `BetalingToestaan.lean` 315 van 327 (daarna nog tien), `BetalingUitvoering.lean` 238 van 243,
`BetalingAansprakelijkheid.lean` 448 van 462. De rest verandert de uitkomst niet.

## Boek 7, titel 17 en 18: verzekering en lijfrente (art. 7:925 tot en met 7:992)

| Onderwerp | Artikelen | Bestand |
|---|---|---|
| Begrippen, mededelingsplicht en haar gevolgen, polis | 7:925–7:933 | `Boek7/Verzekering.lean` |
| Premie, tussenpersoon, opzeggen, melden, verjaring, dwingend recht | 7:934–7:943 | `Boek7/VerzekeringUitkering.lean` |
| Schadeverzekering: belang, overgang met de zaak, som en waarde, bereddingskosten | 7:944–7:953, 7:955–7:960 | `Boek7/Schadeverzekering.lean` |
| Betaling aan de benadeelde, samenloop, subrogatie, dwingend recht | 7:954, 7:961–7:963 | `Boek7/SchadeverzekeringVerhaal.lean` |
| Sommenverzekering: begunstiging, aanvaarding, toestemming, opzet, dwingend recht | 7:964–7:974 | `Boek7/Sommenverzekering.lean` |
| Levensverzekering: premievrij maken, afkopen, belenen, niet betalen, verpanding, verjaring, dwingend recht | 7:975–7:986 | `Boek7/Levensverzekering.lean` |
| Lijfrente | 7:990–7:992 | `Boek7/Lijfrente.lean` |

Alle artikelen hebben een regel. De bevoegdheden om een maatregel van bestuur te maken (7:933 lid 2, 7:940 lid 6, 7:964, 7:976 en 7:978 lid 2) staan als invoer; of die maatregelen er zijn, is niet gezocht. De tabellen van dwingend recht hebben alle dezelfde
vorm: `art7_943_dwang`, `art7_963_dwang`, `art7_974_dwang` en `art7_986_dwang` zeggen per artikel, lid en zin ten nadele van wie niet mag worden afgeweken en met welk gevolg. Een afwijking van een heel lid of artikel raakt ook de beschermde zin.
Gekoppeld: subrogatie (7:962) aan 6:150, 6:154 en 6:197, samenloop aan 6:10, de benadeelde aan 3:277, 6:107 en 6:108, de tussenpersoon (7:936) aan 3:287, de begunstiging aan het derdenbeding (6:253), de erfgenamen en giften bij dode van
Boek 4 en 1:87 en 1:88, verzwijging aan dwaling en bedrog (6:228, 3:44), verjaring en stuiting aan Boek 3, en de levensverzekering van een vermiste aan 1:422. De gekozen lezingen staan met de andere lezing in de kop van elk bestand.

Wat ontbreekt: de Wet aansprakelijkheidsverzekering motorrijtuigen en de Wet op de medische keuringen hebben geen map in Lean. De Zorgverzekeringswet, de Wft, de Faillissementswet (21, 22a en 295), het Wetboek van Burgerlijke Rechtsvordering (156a, 476a,
479l, 479m en 490b) en de Wet inkomstenbelasting 2001 (3.1) hebben er wel een; waar deze titel ze nodig heeft, staat een `vereist`.

### Nagekeken

Op 1 januari 2027, elk lid, door een agent die de regels niet schreef; de herstelde regels daarna een of meer keer door anderen. Zesentwintig echte fouten, elk hersteld met een stelling: acht in 7:925 tot en met 7:943, vier in 7:944 tot en met 7:963,
acht in 7:964 tot en met 7:974 en zes in 7:975 tot en met 7:986. De belangrijkste: een leugen over de ene derde, of over een kind van elf, kostte ook een ander de uitkering (7:930 lid 5); herverzekering viel niet overal buiten de titel (7:927);
bij meer gewonden klopte niet wat buiten beslag bleef (7:954 lid 4); drie verzekeraars verrekenden samen een cent te veel (7:961 lid 3); een herroepen of vervallen begunstiging werd toch onherroepelijk (7:968); wie binnen de termijn betaalde, kreeg
toch rente (7:980 lid 3); en een uitvaartpolis viel in het faillissement (7:986 lid 4).

Breekproef, gevangen van getoetst: `Verzekering.lean` 148 van 148, `VerzekeringUitkering.lean` 246 van 247, de twee bestanden over schadeverzekering 258 van 260, `Sommenverzekering.lean` 262 van 270, en levensverzekering met lijfrente 278 van 315
(daarna nog drie). De rest verandert naar ons oordeel de uitkomst niet: meestal een ander artikelnummer in de toets of een bepaling geldt. Dat is beredeneerd, niet bewezen. Wat daarna nog is gewijzigd, is alleen per definitie getoetst.

## Boek 7, titel 16: franchise (art. 7:911 tot en met 7:922)

Alles staat in `Boek7/Franchise.lean`. Art. 7:918 heeft geen regel: het maakt alleen een maatregel van bestuur mogelijk. Of die er is, is niet gezocht. Gekoppeld aan dochter- en groepsmaatschappijen (2:24a en 2:24b) en aan nietigheid en
vernietigbaarheid (3:40).

### Nagekeken

Op 31 december 2026, elk lid, door een agent die de regels niet schreef; de herstelde regels daarna door een andere. Drie echte fouten, elk hersteld met een stelling: twee regels spraken elkaar tegen over een te lang concurrentiebeding van een
franchisenemer in het buitenland (7:920 lid 2 en 7:922), een losse geheimhoudingsafspraak was verboden (7:914 lid 2 onder b), en tekenen vóór de informatie er was, mocht (7:914 lid 1). De tweede lezing vond geen fout in een regel.

Breekproef: 136 van 136 veranderingen gevangen.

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
- 7:610 lid 2: of een bepaling van titel 9 botst met een van titel 10, blijft per punt invoer. Wat er bij een botsing geldt, beslist `art7_610_lid2_bepalingen` in `ArbeidAlgemeen.lean`; `art7_610_lid2_bewaarneming` rekent dat voor de bewaker in loondienst uit.
- De bevoegde rechter (de kantonrechter van het arrondissement waar de zaak is) en de procedure. "Gerechtelijke bewaring" in 7:605 lid 2 is invoer; de tekst geeft geen artikelnummer, en `WetboekVanBurgerlijkeRechtsvordering` is niet nagegaan.
- Gedeeltelijke bedragen, "voor zover": 7:601 lid 3 rekent met een getal, 7:603 lid 1 met een Bool. Een deel dat over de grens valt, is niet uitgewerkt.
- 7:607: een ceel of ander stuk aan toonder of order is een Bool, geen eigen soort.
- 7:608: de aansprakelijkheid als wederpartij is alleen ja of nee (`Tekortkoming.schadeplichtig`), niet het bedrag.
- 7:609 lid 1: "als een bewaarnemer aansprakelijk" is de schadeplicht van de hotelhouder uit de tekortkoming die de aanroeper meegeeft.
- 3:291 (werking tegen derden) en 3:292 (verdeling van de opbrengst) van het retentierecht zijn niet gekoppeld.

### Gekozen lezingen

- **7:600 en dieren**: een dier is een zaak in de zin van 7:600 via 3:2a lid 2. Andere lezing: alleen zaken in de zin van 3:2. De stelling `art7_600_dier` laat het verschil zien.
- **7:600 en 7:610 lid 2**: bewaren in dienst tegen loon voor zekere tijd voldoet aan beide omschrijvingen. Volgens 7:610 lid 2 gelden de bepalingen naast elkaar, en bij strijd gaan de bepalingen van titel 10 voor (`art7_610_lid2_bepalingen`). Deze regel blijft dus gelden. Andere lezing: de in-dienst-bewaring is alleen een arbeidsovereenkomst en valt dan buiten 7:600.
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

[`HuwelijkVoltrekking.lean`](Boek10/HuwelijkVoltrekking.lean) werkt 10:27–10:34 uit; 10:29 is vervallen, 10:34a hoort bij afdeling 2. `art10_33_erkend` geeft de uitkomst van 10:31, 10:32 en 10:34 lid 1 samen. De
lezingen staan in de kop van het bestand, met de andere erbij.

**Verdrag**: het Haags Huwelijksverdrag 1978 (`Internationaal/HuwelijksVerdrag1978`, BWBV0002012) heeft nog geen regels. Het staat als `vereist` bij 10:27, 10:28, 10:30, 10:31, 10:32, 10:33 en 10:34. Volgens 10:1
gaat het voor. Niet nagegaan: of Nederland het voorbehoud van art. 15 maakte, waarop 10:34 lid 1 lijkt te steunen.

**Nagekeken** op 31 december 2026: elk lid van 10:27–10:34, door een lezer die de regels niet schreef, en de herstelde regels daarna door een tweede. 10 fouten hersteld, elk met een stelling: 10:30 (ieder ander dan de
ambtenaar of een diplomaat), 10:31 lid 1 en 2 ("buiten Nederland"; later geldig naar het recht van welke staat), 10:31 lid 3 (het recht waarnaar werd verwezen verving het recht van de staat), 10:32 onder a (één Bool
voor vier feiten, en niet per band), 10:32 onder b (elke verbreking hielp), 10:32 onder c (geen data), 10:32 onder d en e (de instemming van de ene echtgenoot hief ook de grond van de andere op), 10:33 (nam de uitkomst
van 10:31 en 10:32 als invoer), 10:34 lid 2 (de diplomaat van een buitenlandse staat) en 10:34 lid 3 (rekende niet met 10:30).

Breekproef: 78 veranderingen, 76 gevangen. De overige 2 veranderen de betekenis niet.

## Boek 7, titel 10, afdeling 1 tot en met 6: arbeidsovereenkomst (art. 7:610 tot en met 7:658b)

| Afdeling | Artikelen | Bestand in `Boek7/` |
|---|---|---|
| 1 Algemeen | 7:610–7:614 | `Overeenkomsten.lean` (7:610 lid 1), `ArbeidAlgemeen.lean`; 7:612 lid 1 deels in `Boek3/Handelingsbekwaamheid.lean` |
| 2 Loon | 7:616–7:626 | `ArbeidKetenloon.lean` (7:616a–7:616f), `ArbeidLoon.lean` (7:616, 7:617–7:622), `ArbeidLoonbetaling.lean` (7:623–7:626) |
| 2 Geen arbeid, ziekte, inhouden | 7:628–7:633 | `ArbeidNietWerken.lean` (7:628), `ArbeidOproep.lean` (7:628a, 7:628b), `ArbeidZiekteloon.lean` (7:629), `ArbeidDeskundige.lean` (7:629a), `ArbeidInhouden.lean` (7:630–7:633) |
| 3 Vakantie en verlof | 7:634–7:645 | `ArbeidVakantieOpbouw.lean` (7:634, 7:635, 7:645), `ArbeidVakantieOpnemen.lean` (7:636–7:642), `ArbeidPolitiekVerlof.lean` (7:643) |
| 4 Gelijke behandeling | 7:646, 7:648, 7:649 | `ArbeidGelijkeBehandeling.lean` |
| 5 Bijzondere bedingen | 7:650–7:653a | `ArbeidBedingen.lean` (7:650–7:652), `ArbeidConcurrentie.lean` (7:653, 7:653a) |
| 6 Verplichtingen van de werkgever | 7:654–7:658b | `ArbeidOpgave.lean` en `ArbeidOpgaveWijziging.lean` (7:654, 7:655), `ArbeidGetuigschrift.lean` (7:656, 7:657), `ArbeidVeiligheid.lean` (7:658), `ArbeidReintegratie.lean` en `ZiekteEnOntslag.lean` (7:658a), `ArbeidReintegratie.lean` en `ArbeidDeskundige.lean` (7:658b) |

Alle 61 geldende artikelen hebben een regel, met elk lid.

Vervallen zijn 7:613a tot en met 7:613c, 7:615, 7:627, 7:629b, 7:644, 7:647 en 7:658c. De gekozen lezingen staan in de kop van elk bestand.

**Dwingend recht.** `ArbeidAfwijken.lean` geeft de vorm: mag er ten nadele van de werknemer worden afgeweken, in welke bron (schriftelijk, cao, regeling van een bestuursorgaan) en wat is het gevolg (`Arbeidsdwang.beding`)? Elk artikel vult dat per lid in.

### Om te hergebruiken bij arbeid

- `Arbeidsdwang`, `Afspraakbron` en `collectieveBronnen`: afwijken van titel 10. `art7_614_grond`: het begin van de drie jaar om zo'n beding te vernietigen.
- `Benadelingsverbod`: de werkgever mag wie voor een recht opkomt niet benadelen; elk artikel vult zijn eigen leden en woorden in.
- `Huishoudwerk.valtOnderUitzondering`: huishoudelijk werk op minder dan vier dagen per week.
- `Arbeidsbeurt` en `minutenArbeid`: gewerkte tijd over een tijdvak.
- `Dienstverband.voorgangers` en `binnenZesMaanden`: welke arbeidsovereenkomsten elkaar opvolgen (ook voor 7:668a). `eindeInStukken`: wanneer zoveel maanden vol zijn over meer overeenkomsten.
- `Werktijdafspraak.oproep`: is er een oproepovereenkomst? `Ziekteverzuim`: dagnummer, tijdvak en loon bij ziekte. `Werknemerseis.afwijzen`: een eis zonder verklaring van een deskundige (7:629a en 7:658b).
- `Vakantierecht.saldo`: hoeveel vakantie iemand op een dag nog heeft, wettelijk en bovenwettelijk; `Vakantierecht.uitkering` bij het einde.
- `Proeftijdbeding.loopt` (voor 7:676), `Contractduur` (7:667 en 7:668), `Werkgeversgrond` en `Werknemersfout.bevrijdt` (7:661), `Reintegratieplan` en `Arbeidsaanbod` (7:660a).
- `Loonvorm`, `Loontijdvak` en `werkdagNa`: de vorm van het loon, de betaaldag en het tellen in werkdagen.

### Nagekeken bij arbeid

Elk lid is gelezen door een agent die de regels niet schreef, en de herstelde regels daarna door een andere.

- **7:610–7:614** (1 januari 2027), twee echte fouten, hersteld met een stelling: bij 7:612 lid 2 telde werk van vóór het aangaan mee voor de vier weken (`art7_612_lid2_vervolgens`), en bij 7:610a kon de wederpartij niet bewijzen dat de
  werkende zich nergens toe verbond (`art7_610a_tegenbewijs`). De tweede lezing vond geen fout in een regel.
  Breekproef op `ArbeidAlgemeen.lean`: 84 van 85 gevangen; de andere verandert geen uitkomst.
- **7:616–7:626** (1 januari 2027), tien echte fouten, telkens hersteld met een stelling. De eerste lezing vond er zes: de volgorde na een sprong in de keten (7:616b lid 2, `art7_616e_lid2_daarnaHoger`); verhaal op wie niet aansprakelijk is (7:616d,
  `art7_616d_vanwege`); een betaalplaats buiten de lijst (7:622, `art7_622_geslotenLijst`); een maand vanaf de 31e die een dag te kort was (7:623, `art7_623_maandeinde`); een kortere betaaltermijn die als verboden gold (7:624 lid 1,
  `art7_624_lid1_korter`); en de eisen aan een elektronische loonstrook die niet verplicht was (7:626 lid 3 en 4, `art7_626_lid3_onverplicht`). De tweede lezing vond er drie in het herstel van de keten: een koper boven de top telde mee bij 7:616b lid 4 en bij
  7:616e (`art7_616b_lid4_koperErboven`), en er was verhaal op een hogere partij die nooit was aangesproken (7:616d, `art7_616d_nooitAangesproken`).
  Een slotlezing vond er nog een: een latere dagvaarding nam de werknemer de weg van 7:616b lid 4 af (`art7_616b_lid4_cumulatief`).
  Breekproef: 307 van 326 geldige veranderingen gevangen. De gemiste veranderen geen uitkomst: meestal zit het geval er al door een andere voorwaarde in, of is de grens aan beide kanten gelijk.
- **7:628–7:633** (1 januari 2027). Dit deel is vier keer gelezen, telkens door andere agents, omdat het herstel zelf ook fouten bevatte. Eerste lezing, twaalf fouten: 7:628 lid 6 (dagen in plaats van maanden; een tussenbaan brak de reeks), 7:628a lid 5 (twee keer zes
  maanden was geen jaar), 7:628a lid 8 (loon zonder overeenkomst), 7:628b lid 2 (aansluitende vensters), 7:629 lid 3 onder a (terugval), lid 9 (de hoofdregel ontbrak), lid 10 (ziekte in verlof; twee aansluitende verloven), lid 11 (verlenging van een later tijdvak), lid 12 (wie niet
  ziek is) en een bevinding over art. 75a WAO. Tweede lezing, zeven: de telling over meer overeenkomsten (twee keer), een opvolger die de reeks korter maakte, een nietig deel dat meetelde, een deels ingetrokken oproep (7:628a lid 3), twee ziekten tegelijk (7:629 lid 10) en een
  stelling met de verkeerde betaaldag. Derde lezing, vijf: een los dagje vooraf verlengde de zes of twaalf maanden (twee keer), een tweede ziekte na de AOW-leeftijd (7:629 lid 2), en de betaaldag bij kwartaalloon en na een beding (7:623). Vierde lezing, twee: een contract binnen een ander
  contract (`art7_628_lid6_binnenAnder`) en losse dagen na een hele maand (`eindeInStukken_dagLanger`). Algemeen bewezen is nu dat een extra stuk het einde nooit later maakt (`eindeInStukken_nooitLater`), dat een uitsluiting nooit werkt na de eerste maanden van het contract zelf
  (`art7_628_lid5_eigenPeriode`) en dat een extra band de reeks nooit korter maakt (`reeksVan_groeit`).- **7:634–7:645** (1 januari 2027), vijf lezingen. Eerste lezing, zes fouten: een boeking ging ook af van vakantie uit latere jaren, een latere stuiting veranderde een oude boeking, verzuim door zwangerschap kon vakantie worden (7:636 lid 2), extra dagen ontbraken bij politiek verlof, zwangerschapsverlof viel onder ziekte (7:635), en een gunstigere termijn werd
  geweigerd (7:638 lid 2). Tweede lezing, vijf: afkoop hing af van de peildag (7:640 lid 2, `art7_640_lid2_verkochtVast`), de voorzitter van een waterschap kreeg geen verlof (7:643 lid 3), opbouw terwijl 7:643 niet geldt (lid 4), verlenen na het einde (7:638 lid 6) en zwangerschap buiten het verlof (7:635 lid 1 onder d). Derde lezing, twee: meer verlof dan vergadertijd
  (`art7_643_meerDanVergaderen`) en twee oorzaken van verzuim tegelijk (`art7_635_lid1_tweeOorzaken`); de vierde vond dat die tweede regel na 104 weken nog fout was. De vijfde vond niets meer.
- **7:646–7:653a** (1 januari 2027), drie lezingen. Twee fouten in de regels: een proeftijd die na het aangaan is afgesproken (7:652 lid 3 en 4, `art7_652_lid3_lid4_bijAangaan`) en een boete zonder vermeld bedrag (7:650 lid 1, `art7_650_lid1_bedragVermeld`); daarna nog een: de volgorde van eerdere overeenkomsten (7:652 lid 6, `art7_652_lid6_laatstGeeindigd`).
- **7:654–7:658b** (1 januari 2027), vier lezingen. Eerste lezing, negen fouten in de regels: 7:655 lid 1 onder j, lid 3 (wijziging vooraf gemeld), lid 4 (mondeling; geweigerde wijziging) en lid 5 (raamafspraak), 7:656 lid 5 (verzoek genegeerd voordat het was gedaan), 7:658a (zwangerschap zonder ziekte) en twee koppelingen met de Arbeidsomstandighedenwet. Daarbij bleek ook
  `Arbobeleid.voldoet` in die wet fout: een betere maatregel dan nodig telde als tekort. Tweede lezing, zeven: vier bij opeenvolgende wijzigingen (7:655 lid 3 en 4), een restgevaar na aanpak bij de bron (Arbowet 3), het eigen voorstel van de werkgever (7:658a lid 3) en loonverlies om een plan dat niet hoeft (7:629 lid 3 onder e). Derde lezing, zeven, alle bij wijzigingen tijdens het dienstverband (7:655 lid 3, 4 en 10) en bij wie geen getuigschrift uitreikt (7:656 lid 5). Vierde lezing, een: een tijdelijk contract dat vast
  wordt (`art7_655_lid3_tijdelijkNaarVast`).

### Breekproef op titel 10, afdeling 1 tot en met 6

| Bestand | Gevangen | Gemist |
|---|---|---|
| `ArbeidAfwijken`, `ArbeidAlgemeen` | 85 | 1 |
| `ArbeidKetenloon`, `ArbeidLoon`, `ArbeidLoonbetaling` | 317 | 23 |
| `ArbeidNietWerken`, `ArbeidOproep` | 221 | 12 |
| `ArbeidZiekteloon`, `ArbeidDeskundige`, `ArbeidInhouden` | 237 | 7 |
| `ArbeidVakantieOpbouw`, `ArbeidVakantieOpnemen`, `ArbeidPolitiekVerlof` | 279 | 23 |
| `ArbeidGelijkeBehandeling`, `ArbeidBedingen`, `ArbeidConcurrentie` | 211 | 1 |
| `ArbeidOpgave` (daarna herzien; de herziene regels apart: 33 van 36) | 139 | 11 |
| `ArbeidOpgaveWijziging`, `ArbeidGetuigschrift` | 114 | 2 |
| `ArbeidVeiligheid`, `ArbeidReintegratie` | 63 | 2 |

Een gat dat later is gedicht, is alleen zelf opnieuw geprobeerd en telt als gevangen. Wat is gemist, verandert geen uitkomst: een zoekgrens met speling, een waarde die niet voorkomt, of twee schrijfwijzen die op hetzelfde neerkomen.

Wat ontbreekt: de vervoerovereenkomst van Boek 8 (7:616a en 7:616b) staat niet in Lean; of het om goederenvervoer over de weg gaat, is invoer. Het minimumloon komt uit de Wet minimumloon en minimumvakantiebijslag, die nog geen regels heeft. Het verlof van art. 3:1 Wet arbeid en zorg, het maximumdagloon (17 Wfsv) en de besluiten van het UWV over een langer
tijdvak (24 en 25 WIA, 19 en 71a WAO) zijn invoer. Geen map hebben de Wet arbeid en zorg, de Wet gelijke behandeling van mannen en vrouwen, de Wet allocatie arbeidskrachten door intermediairs, de Wet op de collectieve arbeidsovereenkomst en de Leerplichtwet 1969. Van de maatregel van bestuur bij 7:643 lid 3 is de tekst niet gevonden. Niet gezocht: de ministeriële regelingen van 7:628 lid 8 en 9 en 7:629 lid 2 onder a, de maatregelen van bestuur van 7:628a lid 10, 7:631 lid 3 onder c en d en 7:646 lid 2, en de regeling met de termijn voor het plan van aanpak (7:658a lid 3).

Niet gemodelleerd: bij 7:655 zegt het model niet naar welke cao of regeling een opgave verwijst, en bij art. 3 Arbeidsomstandighedenwet past er maar een maatregel per gevaar in.

## Boek 7, titel 10, afdeling 7 tot en met 11: werknemer, overgang, ontslag, vertegenwoordiger, uitzenden (art. 7:659 tot en met 7:693)

| Afdeling | Artikelen | Bestand in `Boek7/` |
|---|---|---|
| 7 Verplichtingen van de werknemer | 7:659–7:661 | `ArbeidWerknemer.lean` |
| 8 Overgang van een onderneming | 7:662–7:666a | `OvergangOnderneming.lean` |
| 9 Einde van rechtswege en keten | 7:667–7:668a | `OntslagBegrippen.lean`, `EindeVanRechtswege.lean` (7:667, 7:668), `Ketenregeling.lean` (7:668a) |
| 9 Opzeggen | 7:669–7:671 | `Ontslaggronden.lean` (7:669), `OpzegverbodZiekte.lean`, `OpzegverbodMedezeggenschap.lean` en `Opzegverboden.lean` (7:670, 7:670a), `OpzeggingMetInstemming.lean` (7:670a lid 5–8, 7:670b, 7:671) |
| 9 Toestemming, ontbinding, termijn | 7:671a–7:672 | `Ontslagtoestemming.lean` (7:671a), `ArbeidOntbinding.lean` (7:671b, 7:671c), `Opzegtermijnen.lean` (7:672) |
| 9 Transitievergoeding | 7:673–7:673e | `Transitievergoeding.lean` (7:673), `TransitievergoedingCompensatie.lean` (7:673b, 7:673c, 7:673e) |
| 9 Overlijden, proeftijd, staande voet | 7:674–7:680a | `EindeDoorOverlijden.lean` (7:674, 7:675), `DringendeReden.lean` (7:677 lid 1, 7:678, 7:679), `OntslagStaandeVoet.lean` (7:676, 7:677, 7:680a) |
| 9 Rechter en termijnen | 7:681–7:686a | `OntslagVernietiging.lean` (7:680a–7:682a, 7:684), `OntslagHogerBeroep.lean` (7:683), `OntslagProcedure.lean` (7:686, 7:686a) |
| 10 Handelsvertegenwoordigers | 7:687–7:689 | `Handelsvertegenwoordiging.lean` |
| 11 Uitzenden en payroll | 7:690–7:693 | `Overeenkomsten.lean` (7:690), `Uitzendovereenkomst.lean` (7:691, 7:692a lid 1, 7:693), `Payrollovereenkomst.lean` (7:692, 7:692a lid 2–6) |

Alle geldende artikelen hebben een regel. Vervallen zijn 7:673a, 7:673d, 7:680 en 7:685. 7:673e lid 1 onder b, 2° is nog niet in werking; de regel geeft daar altijd niets. Leden die regeling aan een minister of een maatregel van bestuur overlaten, zeggen alleen wie wat mag of moet regelen.
De gekozen lezingen staan, met de andere lezing erbij, in de kop van elk bestand.

### Om te hergebruiken bij ontslag

- `Arbeidscontract` en `Opvolgmaat`: looptijd, bepaalde of onbepaalde tijd, tussentijds opzegbaar, en welke contracten elkaar opvolgen. Dit is een ander type dan `Dienstverband` bij 7:628, dat alleen dagen en werkgever kent.
- `Opzegfeiten.verboden` en `Opzeggeval.resterend`: welke opzegverboden gelden op een dag, en wat 7:670a ervan overlaat. `Opzegverbod.gedurendeLid` scheidt "gedurende" van "wegens"; `Eldersverbod` bevat de verboden in andere wetten.
- `Werkgeversopzegging.wegen`: langs welke weg van 7:671 lid 1 kan de werkgever opzeggen? `Opzegtermijngeval.regelmatigEinde`: de laatste dag bij regelmatige opzegging. `geldloonOver`: het in geld vastgestelde loon over een tijdvak.
- `Transitiegeval.verschuldigd` en `Transitiegeval.hoogstensHelftTransitie`; `Dringendheid.aanwezig`; `Ontslaggrondslag.opTijd`: is het verzoek binnen de vervaltermijn van 7:686a lid 4 gedaan?

### Gekozen lezingen in het ontslagrecht

- **7:663**: het jaar na de overgang loopt tot en met dezelfde datum een jaar later en wordt niet gestuit of verlengd.
- **7:668 lid 4 onder a**: te laat maar voor het einde informeren is niet "niet nagekomen", omdat lid 3 die twee onderscheidt. Andere lezing: te laat telt hier ook.
- **7:668a lid 13 en 14**: de verkorte tussenpoos is hoogstens drie maanden. Andere lezing: niet korter dan drie maanden.
- **7:670a**: de verboden van WOR 21 en vergelijkbare bepalingen zijn "wegens"-verboden en vervallen dus niet.
- **7:668 lid 5**: een contract waarvan de tijd om is en dat niet tijdig is opgezegd, is voortgezet. De regels over opzegtermijn, ontbinding en vergoeding passen dat zelf toe. Een voortzetting volgens lid 4 moet met `Eindegeval.naVoortzetting` worden ingevoerd.
- **7:670 lid 1**: perioden van ziekte die worden samengeteld, zijn een ongeschiktheid, ook rond de AOW-leeftijd en ook bij een andere oorzaak. 7:629 lid 2 is per oorzaak gelezen; daar kan het loon eerder stoppen.
- **7:672 lid 6 en 7:671b lid 9**: eerst de termijn in maanden, dan de proceduretijd eraf, met een maand over, en dan pas het einde van de maand.
- **7:673 lid 4**: tussenpozen tellen niet mee voor de duur. **7:673 lid 2**: het bedrag in de tekst geldt alleen voor 2026; voor een ander jaar is het maximum invoer, en zonder invoer onbekend.
- **7:674 lid 2**: wie op 30 april overlijdt, laat een uitkering na tot en met 30 mei.
- **7:681 lid 1 onder c met 7:649**: opzeggen omdat iemand tijdelijk werkt, valt onder 7:649, anders had de verwijzing geen betekenis. `ArbeidGelijkeBehandeling.lean` leest 7:649 voor andere gevallen smaller.
- **7:691 lid 1, 3 en 4**: op de ingangsdag van een overeenkomst staat vast of eerder werk meetelt: de laatste werkdag is dan hoogstens zes maanden terug. Een vast contract of een krachteloos beding slaat daarna niet terug. Voor de ingang geldt voor het beding de stand van de dag zelf.
- **7:686a lid 4**: de vervaltermijnen tellen als die van Boek 3, en de Algemene termijnenwet verlengt ze.

### Invoer en ontbrekende regelingen bij ontslag

Invoer zijn de oordelen van de rechter, de bedragen en percentages uit ministeriële regelingen en maatregelen van bestuur, en het loonbegrip van 7:668 lid 6 en 7:673 lid 10. Naar de tekst van die regelingen is niet gezocht.
Geen map hebben: de Wet arbeid en zorg, de Wet flexibel werken, de Wet arbeidsvoorwaarden gedetacheerde werknemers in de Europese Unie, de Wet rol werknemers bij Europese rechtspersonen, de Ontslagregeling, de Toeslagenwet, de Wet verplichte deelneming in een bedrijfstakpensioenfonds 2000, de Pensioen- en spaarfondsenwet, de Wet voortgezet onderwijs 2020 en de Wet op de expertisecentra.
Van afdeling 12 (zeevarenden) staat alleen in Lean wat 7:693 uit 7:695 lid 1 nodig heeft.

### Nagekeken bij ontslag

Elk lid is gelezen door een agent die de regels niet schreef, en elk herstel daarna door een andere, tot en met 2 januari 2027. De telling hieronder is die van fouten in een uitkomst of in wat een stelling zegt te bewijzen; twijfels zijn hersteld of als lezing vastgelegd.

| Artikelen | Lezingen | Echte fouten | Voorbeelden, met de stelling die ze nu vangt |
|---|---:|---:|---|
| 7:659–7:666a | 4 | 3 | de werknemer kon een recht van de werkgever vorderen (`art7_663_alleenVerplichtingen`) |
| 7:667–7:668a | 8 | 10 | voortgezet voordat de tijd om was (`art7_668_lid4_eerderGeeindigd`); een cao die de grens voor AOW'ers verlaagde (`art7_668a_lid12_bodem`); verlengd contract van een AOW'er te vroeg vast (`Opzegduur.metKeten_aow`) |
| 7:669–7:671 | 7 | 11 | herroepen voordat er iets te herroepen was (`art7_671_lid2_nietVooraf`); ziekte na het verlof die nooit meetelde (`art7_670_lid1_zwangerNaVerlof`) |
| 7:671a–7:672 | 7 | 8 | een oud verzoek bij het UWV nam het opzegverbod weg (`art7_671b_lid2_anderVerzoek`); ontbinden na een einde dat al vaststond (`art7_671b_en_7_671c_alOpgezegd`) |
| 7:673–7:673e | 7 | 10 | aftrek van vergoedingen die nooit verschuldigd waren (`art7_673_lid5_a_voortgezet`) |
| 7:674–7:680a | 7 | 13 | vergoeding na opzegging van een contract dat al voorbij was (`art7_677_alGeeindigd`); in de Wiv 2017 het aangaan zonder koninklijk besluit (`secretariaat_aangaan`) |
| 7:681–7:686a | 4 | 9 | herstel voor een bestuurder (`art7_682_en_2_134`); achterstallig loon dat kon worden gematigd (`art7_680a_en_7_681`) |
| 7:687–7:693 | 6 | 9 | de zes maanden bij payrolling (`art7_692a_lid3_totaal`); de verkeerde werkgever bij uitzenden (`art7_691_werkgever`) |

De eerste lezingen vonden ontbrekende voorwaarden en verkeerde grensdagen; de latere bijna alleen samenlopen: een contract dat al was opgezegd, voortgezet of afgelopen, twee zwangerschappen kort na elkaar, of een onbekend maximum.

### Breekproef bij ontslag

`tools/breek.py --alles` op elk bestand, na de laatste wijziging of op de gewijzigde regels. Van ongeveer 2.100 geldige veranderingen bleven er ongeveer 65 ongevangen. Volgens de schrijvers geven zij dezelfde uitkomst: de grens ligt elders al vast, of het geval kan niet voorkomen. Alles is gevangen in `DringendeReden`, `EindeDoorOverlijden`, `OntslagStaandeVoet`, `Ontslaggronden`, `OntslagBegrippen` en `OntslagVernietiging`; de meeste missers zitten in `Transitievergoeding`. Ongeveer 25 veranderingen waren voor Lean ongeldig en zijn niet apart bekeken.

## Boek 10, titel 3 afdeling 2 tot en met titel 16

Bron: BWBR0030068, toestand 1 juli 2026 (opgehaald op 2 januari 2027). Met titel 1, titel 2 en titel 3 afdeling 1 (hierboven) heeft nu elk geldend artikel van Boek 10 een regel.

| Titel en onderwerp | Artikelen | Bestand in `Boek10/` |
|---|---|---|
| 3 De echtgenoten en hun vermogen | 10:34a–10:53 | `HuwelijkBetrekkingen.lean` |
| 3 Ontbinding en scheiding van tafel en bed | 10:54–10:59 | `Echtscheiding.lean` |
| 4 Geregistreerd partnerschap | 10:60, 10:63–10:91 | `PartnerschapBetrekkingen.lean`, `PartnerschapEinde.lean` (10:61 en 10:62 stonden er al) |
| 5 Afstamming | 10:92–10:102 | `Afstamming.lean` |
| 6 Adoptie | 10:103–10:112 | `AdoptieNederland.lean`, `Adoptie.lean` |
| 7 Kinderbescherming, ontvoering, onderhoud | 10:113–10:116 | `Familieverdragen.lean` |
| 8 en 9 Corporaties en vertegenwoordiging | 10:117–10:125 | `Corporaties.lean`, `Corporatie.lean` (10:122 stond er al) |
| 10 Goederenrecht | 10:126–10:141 | `Goederenrecht.lean`, `GoederenrechtEffecten.lean` |
| 11 Trust | 10:142–10:144 | `Trust.lean` |
| 12 Erfrecht | 10:145–10:152 | `Erfrecht.lean` |
| 13 en 14 Verbintenissen | 10:153–10:159 | `Verbintenissen.lean` |
| 15 en 16 Zeerecht, luchtrecht, arbitrage | 10:160–10:167 | `ZeerechtArbitrage.lean` |

Vervallen artikelen tellen niet mee; art. 10:115 bestaat niet in de geldende tekst. De gekozen lezingen staan, met de andere erbij, in de kop van elk bestand.

**Gekoppeld.** Waar de aanknoping Nederlands recht oplevert, rekenen de regels met dat recht: art. 1:80a (10:60), 1:116 (10:45 en 10:79), 1:151 en verder (10:56), 1:204 (10:101), 1:212 (10:93), 1:227 tot en met 1:231 (10:105 en 10:106), 2:138 (10:121), 3:3, 3:4, 3:84, 3:86 en 3:290 (10:127 tot en met 10:139), 4:184 (10:149). Art. 10:98 rekent met 10:30 en 10:31.

**Open.** De verdragen en verordeningen waarnaar Boek 10 verwijst, hebben geen regels of geen map: wat zij aanwijzen, is invoer. Dat geldt ook voor de Wet opneming buitenlandse kinderen ter adoptie (10:109), de Wet verevening pensioenrechten bij scheiding (10:51 en 10:85) en de Wet op de formeel buitenlandse vennootschappen (10:124). Wat een vreemd recht zegt, is altijd invoer.

Breekproef (2 januari 2027) op de nieuwe bestanden en `Adoptie.lean`: 252 veranderingen. Vijf werden eerst gemist (10:98, 10:105 lid 3, 10:152 lid 3 en 5); daarvoor is een stelling toegevoegd. Dit deel is nog niet nagekeken door een lezer die de regels niet schreef.

## Interpretatiekeuzes

- "in de gemeente Nissewaard gevestigd" (5:13 lid 3 c) is gelezen als statutaire zetel (2:27 lid 4 a, 2:286 lid 4 d), niet als feitelijk adres. Noemen de statuten van een stichting geen zetel, dan telt de standplaats van de notaris (2:287).
