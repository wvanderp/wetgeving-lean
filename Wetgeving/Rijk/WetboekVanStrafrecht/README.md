# Wetboek van Strafrecht

BWBR0001854, toestand van 2026-12-17, [brontekst](https://wetten.overheid.nl/BWBR0001854/2026-12-17).

Elk geldend artikel heeft een regel. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

Op 26 december 2026 zijn alle artikelen die sinds 1 januari 2024 veranderden naast de officiële tekst gelegd.

**Oud recht.** Voor feiten van vóór een wijziging geldt de gunstigste bepaling (art. 1 lid 2). Twee oude regelingen zijn daarom bewaard, elk in een
eigen bestand: titel XIV tot 1 juli 2024 (`Boek2/Zeden2024.lean`) en de samenloop tot 1 juli 2026 (`Boek1/SamenloopTot2026.lean`). Andere oude
strafmaxima, zoals die van art. 98, 197 en 272, staan alleen in de versiegeschiedenis.
De Wet seksuele misdrijven heeft geen overgangsrecht. De samenloopwet (Stb. 2026, 20) wel: art. III laat het oude maximum gelden voor feiten van vóór
1 juli 2026 en zegt welke eerdere straffen dan tellen (`samenloopMaximum`, `meetellendOvergang`). Over één berechting van feiten van vóór en na die dag zwijgt hij.

**Toekomstig recht.** De bron bevat vier artikelen die nog niet gelden: art. 273fa, 273fb, 273h en 273i, vanaf 1 april 2027. Zij staan in `Boek2/Vanaf2027.lean`, met
hun datum, en tellen niet mee als geldend recht. Art. 285ba (conversiehandelingen) geldt sinds 1 januari 2027 en telt wel mee (`bepalingen2027_ingang`).

## Wat er sinds 1 januari 2024 veranderde

| Vanaf | Wat |
|---|---|
| 1 juli 2024 | Wet seksuele misdrijven: titel XIV is nieuw, met gevolgen in heel Boek 1; seksuele straatintimidatie (429ter); bevel van de Autoriteit online Terroristisch en Kinderpornografisch Materiaal (54a) |
| 1 oktober 2024 | fraude met EU-geld (227c) |
| 1 januari 2025 | kindersekspop (253a); abortuspil door de huisarts (296) |
| 15 mei 2025 | spionage (98d), hogere straf voor staatsgeheimen (98, 98c), een derde erbij voor een buitenlandse mogendheid (tien artikelen) |
| 1 juli 2025 | discriminatie als strafverhoging (44bis, 90quater), ontkennen van genocide (137c), terroristische organisatie (140a), Nederlandse schepen (86, 409, 471) |
| 1 januari 2026 | vijfde boetecategorie bij negen misdrijven, ruimere ontzetting van rechten, verborgen ruimte in een auto (189a), ontneming bij een economische eenheid (36e) |
| 1 juli 2026 | samenloop: de helft erbij in plaats van een derde (57, 58), een later ontdekt feit (63) |
| 17 december 2026 | een jaar op verblijf van een ongewenste vreemdeling (197) |
| 1 januari 2027 | conversiehandelingen strafbaar (285ba), met de verjaring (71) en de ontzetting uit rechten (286); uit Stb. 2026, 294, want het Basiswettenbestand toont die versie nog niet |

Waar vervallen artikelen bleven:

| Oud | Nu |
|---|---|
| 60a | 60 onder c |
| 139h | 254ba |
| 239 (schennis), 240, 240a | 254b, 151d, 151e |
| 240b | 252; de gewoonte is een verzwaring (254) |
| 240c | 250a |
| 248a, 248b | 245 en 246, onder c en d; 251 voor het benaderen |
| 248c | 253 |
| 248d, 248e | 251 |
| 248f, 250 (koppelen) | 245 tot en met 250, want wie een derde laat handelen, handelt zelf (239) |
| 249 | 245 tot en met 250, en 254 voor ambt en zorg |
| 252, 453 | 151f, 430b |
| 253 (kind afstaan voor bedelarij) | geen eigen artikel; hooguit mensenhandel (273f) |
| 254, 254a (dieren) | 254d, 254c |
| 475 | vervallen met de Wet zeevarenden |

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| `Boek1/Straffen.lean` | 1, 9, 18, 23, 74, 88, 91 | legaliteit, soorten straf, geldboete, bouwstenen voor een strafbedreiging |
| `Boek1/Strafmaat.lean` | 9–10, 61 | maxima, verhoging met een derde of de helft, zwaarste straf |
| `Boek1/Rechtsmacht.lean` | 2–8d | waar het wetboek geldt |
| `Boek1/Straftoemeting.lean` | 9a–27 | schuldigverklaring zonder straf, voorwaardelijke straf, taakstraf, vervangende hechtenis |
| `Boek1/BijkomendeStraffen.lean` | 28–36 | ontzetting, verbeurdverklaring, openbaarmaking |
| `Boek1/Ontzettingsvonnis.lean` | 28, 29, 31 | van wanneer tot wanneer een ontzetting geldt; het kiesrecht is altijd ten minste drie jaar weg |
| `Boek1/Maatregelen.lean` | 36b–38z | onttrekking, ontneming, schadevergoeding, tbs, ISD, vrijheidsbeperking |
| `Boek1/Strafuitsluiting.lean` | 39–44a | strafuitsluitingsgronden, recidive, ambtsplicht, discriminatie, kroongetuige |
| `Boek1/Deelneming.lean` | 45–54a | poging, voorbereiding, deelneming, rechtspersonen, drukpers |
| `Boek1/Samenloop.lean`, `Boek1/SamenloopTot2026.lean` | 55–63 | samenloop, en de regel van vóór 1 juli 2026 |
| `Boek1/Verval.lean` | 64–77 | klacht, verjaring, ne bis in idem, transactie |
| `Boek1/Jeugd.lean` | 77a–77za | jeugdstrafrecht |
| `Boek1/Begrippen.lean` | 78–90novies | begrippen, terroristisch misdrijf |
| `Boek1/Artikelnummer.lean` | – | artikelnummers en reeksen ("de artikelen 92 tot en met 96") |
| `Boek2/Strafbepaling.lean` | – | hoe een strafbepaling is vastgelegd |
| `Boek2/Staat.lean` | 92–130b | titel I–IV: staat, Koning, bevriende staten, kiesrecht |
| `Boek2/OpenbareOrde.lean`, `Boek2/Drank.lean` | 131–152 | titel V |
| `Boek2/GevaarEnVernieling.lean`, `Boek2/Gemeengevaar.lean` | 157–176c | titel VII |
| `Boek2/OpenbaarGezag.lean` | 177–207b | titel VIII en IX: openbaar gezag, meineed |
| `Boek2/Valsheid.lean` | 208–238 | titel X–XIII: geld, zegels, geschrift, burgerlijke staat |
| `Boek2/Zeden.lean`, `Boek2/GeweldZedenMensenhandel.lean` | 239–254d | titel XIV |
| `Boek2/Zeden2024.lean` | – | titel XIV zoals hij gold tot 1 juli 2024, naast de nieuwe |
| `Boek2/Vanaf2027.lean` | 273fa–273i | wat op 1 april 2027 gaat gelden |
| `Boek2/PersoonEnVrijheid.lean` | 255–286a | titel XV–XVIII: verlating, belediging, geheimen, vrijheid |
| `Boek2/LevenEnLichaam.lean` | 287–309 | titel XIX–XXI |
| `Boek2/Vermogen.lean` | 310–349 | titel XXII–XXVI |
| `Boek2/Vernieling.lean` | 350–354b | titel XXVII |
| `Boek2/Ambtsmisdrijven.lean` | 355–380 | titel XXVIII |
| `Boek2/Scheepvaart.lean` | 381–415c | titel XXIX |
| `Boek2/Begunstiging.lean` | 416–421 | titel XXX, XXXA en XXXI |
| `Boek2/Samenhang.lean` | – | stellingen over heel Boek 2 |
| `Boek3/Overtredingen.lean` | 424–437ter | de overtredingen waarmee de APV rekent |
| `Boek3/VeiligheidEnOrde.lean` | 424–442a | titel I en II |
| `Boek3/GezagEnOverig.lean` | 443–479 | titel III–IX en de slotbepaling |

## Hoe een misdrijf is vastgelegd

Elk artikel van Boek 2 en 3 heeft een `Strafbepaling` (`art310`, `art312_lid1`): de plaats in de wet en de bedreigde straf. Daarnaast zegt
een functie of de bestanddelen zijn vervuld, of welk lid geldt. De rest volgt uit Boek 1:

- `Strafbepaling.maxima`: het maximum in dagen en euro's;
- `Strafbepaling.verjaring`: de verjaringstermijn;
- `Strafbepaling.voorbereidingStrafbaar`: of voorbereiding strafbaar is.

Bewijswaardering en open normen, zoals "wederrechtelijk" of "te duchten", zijn invoer.

## Gekozen lezingen

De docstring bij de regel noemt steeds de andere lezing.

Boek 1:

- **Jaar.** Art. 88 stelt een maand op dertig dagen en zegt niets over een jaar. Een jaar is hier twaalf maanden.
- **Rechtsmacht.** De eis dat het feit ook ter plaatse strafbaar is, geldt in art. 8c alleen voor onderdeel b.
- **Terroristische verzwaring.** "Een tijdelijke gevangenisstraf van ten hoogste vijftien jaren" betekent: het maximum is precies vijftien jaar.
- **Ontneming.** Een misdrijf van de vijfde categorie (art. 36e lid 3) omvat er ook een van de zesde.
- **Tbs met voorwaarden.** De voorwaarde zelf vergt geen bereidverklaring.
- **Tussenpersoon.** Zonder bevel tot ontoegankelijkmaking biedt art. 54a geen bescherming tegen vervolging.
- **Verjaring van een poging.** Die volgt het verlaagde maximum.
- **Samenloop.** De gijzeling van art. 36f telt in art. 60 als vervangende vrijheidsstraf. Bij meer hoofdstraffen telt voor de ontzetting hun som.
- **Verjaring van seksuele misdrijven.** "Ten aanzien van een persoon onder de achttien" in art. 70 en 77d hoort bij de hele reeks, niet alleen bij art. 241.
- **Discriminatie.** Art. 10 en 18 noemen art. 44bis niet, dus de gewone grenzen van vijfentwintig jaar en een jaar hechtenis blijven.

Boek 2:

- **Wil.** Bij schuldaanranding en schuldverkrachting moet de wil echt ontbreken; een onjuist vermoeden is niet genoeg.
- **Leeftijdsgenoten.** Met dwang, geweld of bedreiging is een situatie nooit gelijkwaardig (art. 247 en 248 lid 3).
- **Vlag.** "Op grond van" in art. 409 is "in strijd met".
- **Drukpers.** Art. 132 lid 3 geldt niet voor lid 2. In art. 418 en 419 is elk van de twee onderdelen genoeg.
- **Getuigen.** "Het vorige lid" in art. 192 lid 3 is lid 1.
- **Gedragsaanwijzing.** Alleen het overtreden van een rechtmatig gegeven aanwijzing is strafbaar (art. 184a lid 1).
- **Verhogingen.** Meer gronden binnen art. 254 of 285 worden niet gestapeld. Bij vernieling telt art. 354a wel bovenop art. 354.
- **Tikfout.** "Vijften jaren" in art. 161 is vijftien jaren.
- **Bijkomende straffen.** "Doodslag" en "moord" in art. 295 zijn art. 287–289.
- **Abortus.** De uitzondering van art. 296 lid 5 dekt met toestemming van de vrouw ook lid 2.
- **Smaad.** Art. 266 is geen restbepaling voor smaad die gerechtvaardigd was.
- **Luchthaven.** De dood telt in art. 385d niet als zwaar lichamelijk letsel.
- **Witwassen.** Eenvoudig witwassen blijft dat ook bij een gewoonte.
- **Geweld en zeden.** Het wetboek definieert "geweldsdelict" en "zedendelict" niet. Een zedendelict is een misdrijf uit titel XIV; voor feiten van
  vóór 1 juli 2024 geldt de oude titel. Een
  geweldsdelict is een misdrijf waarvan de omschrijving geweld noemt; is geweld één van meer middelen, dan moet het bewezen zijn.

Boek 3:

- **"Waarin wordt voorzien".** De APV wijkt als de delictsomschrijving in de situatie vervuld is. Poging en deelneming tellen niet mee.
- **Opdringen en volgen.** "Met een of meer anderen" in art. 426bis hoort bij opdringen en volgen, niet bij belemmeren.
- **Burgerlijke stand.** Wie een register bewaart, valt voor ontbrekende huwelijksstukken niet onder art. 466.

## Koppelingen

- De APV Nissewaard gebruikt art. 157–163, 350–352 en 424–437ter, het [Uitvoeringsbesluit ex artikel 437](../UitvoeringsbesluitArt437/README.md)
  wijst de handelaar van art. 437 aan.
- De Rijkswet op het Nederlanderschap rekent bij intrekking (art. 14 lid 2) met titel I–IV en met art. 83, 134a en 205. Doordat art. 98 naar acht jaar
  ging, kan een lek van staatsgeheimen nu het Nederlanderschap kosten.
- De Gemeentewet laat een verklaring voor de onderzoekscommissie alleen toe als bewijs van meineed (art. 207 lid 1).
- Waar het wetboek naar het [Wetboek van Strafvordering](../WetboekVanStrafvordering/README.md) verwijst, rekent het met dat artikel zelf. Omgekeerd
  volgen art. 51e, 67 lid 1, 151da, 160 en 167a daarvan al de nieuwe nummers.
- De Wet op de economische delicten gebruikt de straffen en maatregelen van Boek 1, de Awb het daderschap van art. 51.
- De [Grondwet](../Grondwet/README.md) begrenst het wetboek: geen straf zonder wet, geen doodstraf, en verlies van het kiesrecht alleen na
  een jaar gevangenisstraf ([Samenhang/Grondwet.lean](Samenhang/Grondwet.lean)). Ook de ambtsmisdrijven van bewindspersonen (art. 355),
  het binnentreden (art. 370) en het briefgeheim (art. 371) rekenen met haar.
- De [Postwet 2009](../Postwet2009/README.md) bepaalt wie een verlener van de universele postdienst is, en dus welke postzegels art. 216 lid 2
  beschermt ([Samenhang/Postzegels.lean](Samenhang/Postzegels.lean)).
- Het [Burgerlijk Wetboek](../BurgerlijkWetboek/README.md) bepaalt welke organisatie verboden is; doorgaan is strafbaar volgens art. 140 lid 2 en 184a lid 2
  ([Samenhang/VerbodenOrganisatie.lean](Samenhang/VerbodenOrganisatie.lean)).
- De schadevergoedingsmaatregel (art. 36f) rekent met de onrechtmatige daad van art. 6:162 BW, het noodbevel (art. 443) met de Gemeentewet, en
  de identiteitsbewijzen (art. 231, 438 en 447e) met de Wet op de identificatieplicht.

## Heimelijk filmen en opnemen

[Samenhang/HeimelijkOpnemen.lean](Samenhang/HeimelijkOpnemen.lean) loopt met één opname, beeld en geluid, langs art. 139a, 139b, 139c, 139f, 252, 254ba en 441b. Vier scenario's met variaties rekenen ermee:
[een pencamera op straat](Scenarios/PencameraOpStraat.lean), [een camera in de kleedkamer](Scenarios/CameraInDeKleedkamer.lean), [een regisseur die tegen een acteur schreeuwt](Scenarios/RegisseurScheeuwtTegenActeur.lean) en
[een telefoongesprek](Scenarios/TelefoongesprekOpgenomen.lean). Een vijfde, [een presentatie met een slimme bril](../../Europa/AVG/Scenarios/PresentatieMetSlimmeBril.lean), staat bij de AVG.

Interpretatiekeuze (`Lezing441b`): is een camera die de fabriek in een pen of bril bouwt "aangebracht" (art. 441b)? De memorie van toelichting noemt wel een camera in een koffer, maar vraagt ook "een extra activiteit". Alleen voor zo'n ingebouwde
camera op een openbare plaats maakt de keuze uit (`lezing_maaktUit`).

### Breekproef

Op 2 januari 2027 zijn alle 191 veranderingen in de nieuwe regels over heimelijk opnemen geprobeerd, verdeeld over zeven regelingen en drie uitspraken. 167 werden meteen gevangen. Voor 15 is daarna een stelling geschreven. De 9 die overblijven, veranderen de uitkomst
niet (zoals de jaarstukken van een stichting onder het lichte regime) of raken alleen een datum of bronvermelding.

## Wat zonder regel bleef

- Vervallen artikelen. Zij staan niet in `bron/artikelen.txt`; de kop van elk bestand noemt ze.
- Art. 38 lid 8: een algemene maatregel van bestuur kan de procedure van tbs met voorwaarden regelen.
- De strafbepalingen van de Kernenergiewet waarnaar art. 83 en 421 verwijzen, en de inhoud van de Wet afbreking zwangerschap, het Wetboek
  van Koophandel, de Rijkswet nationaliteit zeeschepen en de Wet internationale misdrijven. Of aan die wetten is voldaan, is invoer.
