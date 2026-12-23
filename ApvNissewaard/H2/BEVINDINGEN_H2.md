# Bevindingen Hoofdstuk 2

De formalisering volgt [APV Nissewaard CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8),
met de [vastgelegde artikeltekst](../../bron/tekst/H2.md) als werkbron.
De [bronnen en vervolgtaken](../../TODO.md) leggen vast waar externe definities, besluiten en
beleidsregels de invoer voor het model leveren.

## Status van artikelen

- Vervallen volgens titel of artikeltekst: 2:2, 2:4, 2:5, 2:7, 2:8, 2:10a, 2:10b, 2:13,
  2:18, 2:19a, 2:20, 2:22, 2:41a, 2:54, 2:55, 2:56, 2:61, 2:69 en 2:70.
- 2:65 is gereserveerd. De titel “Bedelarij” bevat op zichzelf geen norm.
- Twee geldende artikelen dragen het nummer 2:38a. De regeling tegen een malafide
  ondernemersklimaat staat onder `art2_38a_…`, de definitie uit afdeling 7 onder
  `art2_38a_2_…` en in de dekking als 2:38a#2.
- De extractie normaliseert 2.37d tot 2:37d en het opschrift van 2.38 tot 2:38.

## Tekst, interpretaties en parameters

| Artikel | Bevinding en modelkeuze |
|---|---|
| 2:1, 2:3 | De Wom-uitzondering van 2:1 geldt voor het hele artikel. In 2:3 lid 4 passen we de weekendregel toe op de uiterste termijn van lid 1. De feestdagen zijn die van de Algemene termijnenwet. Voor de “werkdag” telt ook Goede Vrijdag niet mee, hoewel lid 4 die niet noemt. “Na 12.00 uur” is strikt, “vóór 12.00 uur” betekent bij minuutprecisie uiterlijk 11.59 uur. Het bewijs in `OpenbareOrde.lean` laat zien dat een latere betoging daardoor een eerdere termijn kan hebben. Afwijking in lid 5 betreft de termijn. |
| 2:9 | De letterlijke conjunctie van de vier belangen en de ruimere alternatieve lezing zijn beide beschikbaar. Voor 2:6 en 2:9 is geen aanwijzingsbesluit gevonden. De besluiten zijn invoer (`H2/Aanwijzing.lean`); zonder besluit geldt het verbod nergens. |
| 2:10 | Lid 4 a wijst naar 2:27 lid 2. Daar staat dat het terras bij de inrichting hoort. De definitie staat in 2:27 lid 1 b. Terrassen en voorwerpen van lid 4 vragen naleving van nadere regels. Het evenementen- en standplaatsbegrip komt uit 2:24 en 5:17. |
| 2:11–2:12, 2:46, 2:64 | De afbakening hangt af van de soort activiteit, de locatie en toepasselijke hogere regels. Waar dit een invoerfeit is, omvat het die combinatie. 2:12 lid 2 bevat verplichte weigeringsgronden in afwijking van 1:8. |
| 2:19 en 2:64 | Afstanden zijn in gehele centimeters. “Lager dan 2,2 meter”, “grotere afstand dan 0,25 meter” en “binnen dertig meter” hebben strikte grenzen. Voor de bijenafscheiding gelden inclusieve ondergrenzen voor hoogte en een inclusieve bovengrens voor afstand. |
| 2:24 | Lid 2 krijgt voorrang bij overlap met lid 1, bijvoorbeeld bij een sportwedstrijd op de weg. Beide lezingen en het verschil zijn uitgewerkt. De verwijzingen tussen 2:24 en 5:22 kunnen bij overlap twee consistente classificaties geven. Risicoklassen hangen af van beleidsregels die als invoer dienen. |
| 2:25 | Beslis- en aanvraagtermijnen zijn nominaal. Snelle ontvangst, afwezigheid van verlenging en het meetellen van de evenementdag op de grens zijn voorwaarden bij de vergelijking van termijnen. Een verbodsbesluit tegen een gemeld categorie 0-evenement is een afzonderlijke handeling. |
| 2:27–2:28 | De lijst van 2:27 lid 2 is zelfstandig toegepast. Daardoor kan een bezorgbedrijf zonder publieksruimte toch een openbare inrichting zijn. Bijbehorende terrassen en aanhorigheden behoren tot dezelfde inrichting. |
| 2:28a–2:28b | Identiteitsbewijs, verblijfstitel, bewijs van arbeid, handelsregisternummer, recht op de ruimte en VOG worden getoetst aan de wet die ze regelt. 2:28a lid 2 a noemt de Wet op de identificatieplicht niet; wij lezen “geldig identiteitsbewijs” zo. Onderdeel c (“exploitant of leidinggevende(n)”) geldt voor ieder van hen. Bij een nog te openen inrichting kan een vestigingsnummer ontbreken, terwijl onderdeel f geen uitzondering kent. 2:28b lid 2 d verwijst naar een afwezig vijfde lid; het model leest d als afwegingsvoorschrift voor lid 2 a. Bij lid 2 e geldt “binnen drie jaar” (kalenderjaren) voor exploitatie én sluiting. Letterlijk hoort de termijn alleen bij “geëxploiteerd”; dan telt ook een oude sluiting onder een andere exploitant mee. |
| 2:28g–2:28i | Eén maand (2:28g) en twee weken (2:28i) volgen de kalender en de Algemene termijnenwet (art. 145 Gemeentewet); de twee jaar van 2:28h g zijn kalenderjaren. De bewijsstelling voor 2:28h g groepeert verzoek en weigering in hetzelfde dossier en tijdvenster. Met afzonderlijke datums van verzoek en weigering moet de periode opnieuw worden getoetst. In 2:28i geldt toestemming tot de dag van beslissing in het dagmodel. |
| 2:29–2:31 | Sluitingstijden gebruiken lokale kloktijd en halfopen intervallen. Lid 7 verwijst naar 2:28 lid 4 a, dat ontbreekt. We lezen dit als de winkelvrijstelling van lid 2 a. Een inrichting in een gewone winkel moet daardoor om 22.00 uur dicht, een inrichting in een benzinestation of andere vrijgestelde winkel nooit (`art2_29_lid7_vrijgesteldeWinkel`). In lid 9 zijn de letterlijke verwijzing naar leden 1 en 6 en een alternatieve lezing uitgewerkt; zonder afvalstoffen voorziet de Wet milieubeheer op de peildatum nooit, zodat lid 9 voor het openhouden geen betekenis meer heeft (`art2_29_lid9_geenAfvalstof`). De klokwissel van lid 8 volgt uit het Besluit vaststelling zomertijd. Een besluit van 2:30 dat over een moment niets zegt, laat 2:29 gelden. Het personeelvoorbehoud in 2:31 b is beperkt tot gewone sluitingstijd. Een besluit op grond van 2:28 lid 3 (vrijgestelde categorieën) is niet gevonden. |
| 2:33 | Het bereik “2:28 tot en met 2:30” omvat in dit model 2:28a–2:28i. |
| 2:34a–2:34c | De Alcoholwet bepaalt wie paracommercieel is, wat alcoholhoudende drank is en welke activiteit een vergunning vraagt. Is de horeca verpacht, dan geldt 2:34b niet. De schenktijd eindigt inclusief 00.00 uur. De sportuitloop vult de reguliere schenktijd aan. Een studentensportvereniging valt onder lid 1 én 3; het model kiest lid 1. 2:34b noemt de ontheffing van art. 4 lid 4 Alcoholwet (ten hoogste twaalf dagen) niet; zij volgt uit de wet. In lid 6 is gekozen voor een maximum per soort bijeenkomst per kalenderjaar. Een bijeenkomst die onder beide valt telt voor beide maxima. |
| 2:36, 2:37a–2:37d | “Binnen drie dagen” (2:36) volgt de Algemene termijnenwet. De logiesbegrippen komen uit de laatste tekst van het Bouwbesluit 2012, dat op 1 januari 2024 is ingetrokken. Aangewezen plaatsen, nadere regels en beleidsregels zijn de besluiten van het college uit 2021 en 2022. “Volledig eigenaar” (2:37b lid 4 b) omvat in het model ook de appartementseigenaar. De vergunning van 2:37b lid 5 is gelezen als die van lid 1. Afdeling 6A geldt sinds 17 juli 2021, zodat de overgangstermijn van 2:37d op 17 november 2021 eindigde. De Akkers en Vriesland zijn pas vier dagen eerder aangewezen; voor later aangewezen plaatsen kent 2:37d geen eigen termijn (`art2_37d_besluitII_vlakVoorEinde`). |
| 2:38, 2:38a | 2:38 lid 5 mist een doelvergunning, omdat lid 3 alleen een gedoogplicht bevat. Dezelfde weigeringsregel heeft wel een toepassingsobject in 2:38a lid 5. |
| 2:38a#2–2:40 | De Wet op de kansspelen en de Verordening speelautomatenhal bepalen zelf wat zij regelen. Voor 2:39 blijven vooral behendigheidsspelen om geld over. 2:40 zegt niets over een inrichting die hoog- noch laagdrempelig is; voor de andere twee volgt het art. 30c lid 2 van de wet (`art2_40_volgt_art30c`). |
| 2:10 lid 7 | Buiten openbare samenkomsten en vermakelijkheden volgt lid 7 de verdeling van art. 160 lid 1 onder b en 174 lid 3 Gemeentewet (`art2_10_lid7_volgt_art160`). Bij een openbare vermakelijkheid buiten een publiek gebouw wijst lid 7 het college aan, art. 174 lid 3 de burgemeester. |
| 2:42–2:45 | Welke rechthebbende kan toestemmen blijft open (zie H1). De “of” in de uitzonderingen van 2:43 en 2:44 is letterlijk gemodelleerd. “Erfgereedschap” blijft een broncategorie. In 2:45 leest het model “buiten de daarin gelegen wegen of paden” als beperking van het verbod in gemeentelijk groen. |
| 2:48–2:50 | De oude verwijzing naar de Drank- en Horecawet is opgenomen bij de Alcoholwet. Tijdsbeperkingen van een aanwijzing onder 2:48a zitten in de toepasselijkheid van het besluit. In 2:50 horen redelijk doel en hinder alleen bij de eerste gedraging. |
| 2:59–2:60 | Lid 3 van 2:59 wordt letterlijk op een aanlijn- en/of muilkorfgebod toegepast. De voorwaarden uit 2:60 zijn afhankelijk van locatie, dier en het afzonderlijke aangewezen verbod. De Wet milieubeheer wordt daar op de pre-Omgevingswetdatum gelezen. |
| 2:73–2:74c | De kop van 2:73 geeft in de leden geen afzonderlijk tijdvenster. 2:73a heeft dat wel. De vermoedelijke strijd met 2:73a is een afzonderlijk oordeel in 2:73b. De bevelsplicht in 2:74b lid 3 verwijst letterlijk naar de verzameling van lid 1. Kalendermaanden en het jaar voor herhaling in 2:74c worden buiten het dagmodel bepaald. |
| 2:75–2:79 | De concrete aanwijzingen en de stappen uit de aanpak woonoverlast worden als invoer aangeleverd. De genoemde APV-voorschriften en hinderbronnen zijn limitatieve lijsten. De voorwaarden uit de Gemeentewet zijn nu formeel gekoppeld: 2:75 leest "tijdelijk" als de twaalf uur van art. 154a lid 7; 2:76 voegt niets toe aan art. 151b; 2:79 lid 1 is de zorgplicht van art. 151d lid 1 en de looptijd van het verbod in lid 3 volgt uit art. 151d lid 3 (tien dagen, ten hoogste vier weken). 2:77 lid 2 noemt "andere voor een ieder toegankelijke plaatsen" zonder ze aan te wijzen, terwijl art. 151c lid 1 "bij verordening aan te wijzen plaatsen" vraagt; of de hele categorie als aanwijzing geldt, is open. |

`Plaats.vanH1` verbindt de compacte beslisgegevens met APV 1:1. De begrippen weg en openbare
plaats blijven afzonderlijk beschikbaar. Open normen worden beoordeeld door het daarvoor
bevoegde orgaan of de rechter. Voor tijdsregels zonder uitgewerkte kalender specificeert het
model de nominale duur of neemt het de kalendergrens als invoer.

Coverage koppelt declaraties aan artikelnummers. De bevindingen en brontaken beschrijven welke
interpretaties en externe afhankelijkheden achter die koppeling liggen.
