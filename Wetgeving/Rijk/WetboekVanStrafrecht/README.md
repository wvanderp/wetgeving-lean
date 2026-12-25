# Wetboek van Strafrecht

BWBR0001854, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0001854/2024-02-09).

Elk geldend artikel heeft een regel. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

De toestand gold van 1 januari tot 1 juli 2024, dus op 9 februari 2024. De Wet seksuele misdrijven, die titel XIV herschreef, trad pas op
1 juli 2024 in werking en zit er niet in. Drie dingen zijn al wel van nu: de boetebedragen (art. 23, per 1 januari 2026), art. 151f (tot 1 juli 2024 art. 252,
in `Boek2/Drank.lean`) en art. 430b (tot 1 juli 2024 art. 453, in `Boek3/GezagEnOverig.lean`).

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
| `Boek1/Strafuitsluiting.lean` | 39–44a | strafuitsluitingsgronden, recidive, ambtsplicht, kroongetuige |
| `Boek1/Deelneming.lean` | 45–54a | poging, voorbereiding, deelneming, rechtspersonen, drukpers |
| `Boek1/Samenloop.lean` | 55–63 | samenloop |
| `Boek1/Verval.lean` | 64–77 | klacht, verjaring, ne bis in idem, transactie |
| `Boek1/Jeugd.lean` | 77a–77za | jeugdstrafrecht |
| `Boek1/Begrippen.lean` | 78–90novies | begrippen, terroristisch misdrijf |
| `Boek1/Artikelnummer.lean` | – | artikelnummers en reeksen ("de artikelen 92 tot en met 96") |
| `Boek2/Strafbepaling.lean` | – | hoe een strafbepaling is vastgelegd |
| `Boek2/Staat.lean` | 92–130b | titel I–IV: staat, Koning, bevriende staten, kiesrecht |
| `Boek2/OpenbareOrde.lean` | 131–151c | titel V |
| `Boek2/GevaarEnVernieling.lean`, `Boek2/Gemeengevaar.lean` | 157–176c | titel VII |
| `Boek2/OpenbaarGezag.lean` | 177–207b | titel VIII en IX: openbaar gezag, meineed |
| `Boek2/Valsheid.lean` | 208–238 | titel X–XIII: geld, zegels, geschrift, burgerlijke staat |
| `Boek2/Zeden.lean`, `Boek2/GeweldZedenMensenhandel.lean` | 239–254a | titel XIV |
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
- **Samenloop.** De gijzeling van art. 36f telt in art. 60a als vervangende vrijheidsstraf.

Boek 2:

- **Drukpers.** Art. 132 lid 3 geldt niet voor lid 2. In art. 418 en 419 is elk van de twee onderdelen genoeg.
- **Getuigen.** "Het vorige lid" in art. 192 lid 3 is lid 1.
- **Gedragsaanwijzing.** Alleen het overtreden van een rechtmatig gegeven aanwijzing is strafbaar (art. 184a lid 1).
- **Verhogingen.** Verhogingen met een derde binnen art. 248 en 285 worden niet gestapeld. Bij vernieling telt art. 354a wel bovenop art. 354.
- **Tikfout.** "Vijften jaren" in art. 161 is vijftien jaren.
- **Bijkomende straffen.** "Doodslag" en "moord" in art. 295 zijn art. 287–289.
- **Abortus.** De uitzondering van art. 296 lid 5 dekt met toestemming van de vrouw ook lid 2.
- **Smaad.** Art. 266 is geen restbepaling voor smaad die gerechtvaardigd was.
- **Luchthaven.** De dood telt in art. 385d niet als zwaar lichamelijk letsel.
- **Witwassen.** Eenvoudig witwassen blijft dat ook bij een gewoonte.
- **Geweld en zeden.** Het wetboek definieert "geweldsdelict" en "zedendelict" niet. Een zedendelict is een misdrijf uit titel XIV. Een
  geweldsdelict is een misdrijf waarvan de omschrijving geweld noemt; is geweld één van meer middelen, dan moet het bewezen zijn.

Boek 3:

- **"Waarin wordt voorzien".** De APV wijkt als de delictsomschrijving in de situatie vervuld is. Poging en deelneming tellen niet mee.
- **Opdringen en volgen.** "Met een of meer anderen" in art. 426bis hoort bij opdringen en volgen, niet bij belemmeren.
- **Burgerlijke stand.** Wie een register bewaart, valt voor ontbrekende huwelijksstukken niet onder art. 466.

## Koppelingen

- De APV Nissewaard gebruikt art. 157–163, 350–352 en 424–437ter, het [Uitvoeringsbesluit ex artikel 437](../UitvoeringsbesluitArt437/README.md)
  wijst de handelaar van art. 437 aan.
- De Rijkswet op het Nederlanderschap rekent bij intrekking (art. 14 lid 2) met titel I–IV en met art. 83, 134a en 205.
- De Gemeentewet laat een verklaring voor de onderzoekscommissie alleen toe als bewijs van meineed (art. 207 lid 1).
- Waar het wetboek naar het [Wetboek van Strafvordering](../WetboekVanStrafvordering/README.md) verwijst, rekent het met dat artikel zelf.
- De Wet op de economische delicten gebruikt de straffen en maatregelen van Boek 1, de Awb het daderschap van art. 51.
- De [Grondwet](../Grondwet/README.md) begrenst het wetboek: geen straf zonder wet, geen doodstraf, en verlies van het kiesrecht alleen na
  een jaar gevangenisstraf ([Samenhang/Grondwet.lean](Samenhang/Grondwet.lean)). Ook de ambtsmisdrijven van bewindspersonen (art. 355),
  het binnentreden (art. 370) en het briefgeheim (art. 371) rekenen met haar.
- De [Postwet 2009](../Postwet2009/README.md) bepaalt wie een verlener van de universele postdienst is, en dus welke postzegels art. 216 lid 2
  beschermt ([Samenhang/Postzegels.lean](Samenhang/Postzegels.lean)).
- De schadevergoedingsmaatregel (art. 36f) rekent met de onrechtmatige daad van art. 6:162 BW, het noodbevel (art. 443) met de Gemeentewet, en
  de identiteitsbewijzen (art. 231, 438 en 447e) met de Wet op de identificatieplicht.

## Wat zonder regel bleef

- Vervallen artikelen. Zij staan niet in `bron/artikelen.txt`; de kop van elk bestand noemt ze.
- Art. 38 lid 8: een algemene maatregel van bestuur kan de procedure van tbs met voorwaarden regelen.
- De strafbepalingen van de Kernenergiewet waarnaar art. 83 en 421 verwijzen, en de inhoud van de Wet afbreking zwangerschap, het Wetboek
  van Koophandel en de Wet zeevarenden. Of aan die wetten is voldaan, is invoer.
