# Wetboek van Strafvordering

BWBR0001903, toestand van 2026-07-01, [brontekst](https://wetten.overheid.nl/BWBR0001903/2026-07-01).

Elk geldend artikel heeft een regel. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

Dit is het wetboek van 1921, niet het nieuwe Wetboek van Strafvordering.

Op 26 december 2026 zijn alle artikelen die sinds 1 januari 2024 veranderden naast de officiële tekst gelegd.

## Wat er sinds 1 januari 2024 veranderde

| Vanaf | Wat | Staatsblad |
|---|---|---|
| 1 juli 2024 | nieuwe nummers van seksuele misdrijven (51e, 151da, 160, 167a, 195g, 481, 551, 6:4:8); voorschot ook bij een overtreding (6:4:2); medebrenging van een gedetineerde verdachte (260, 278–280) | 2024, 59; 2021, 220 |
| 1 januari 2025 | het slachtoffer verklaart over voorwaarden bij tbs en jeugd (6:6:10, 6:6:19, 6:6:32, 6:6:37) | 2021, 220 |
| 4 februari 2025 | geheimhouding bij gebruikers- en verkeersgegevens en bij ontoegankelijk maken (125p, 126na, 126ua, 126bb, 126ii) | 2025, 21 |
| 15 mei 2025 | spionage bij het vorderen van voorwerpen (551); verschijningsplicht bij het hof (412) | 2025, 76; 2025, 124 |
| 1 juli 2025 | verplicht verschijnen (258a), slachtoffergegevens uit het dossier (149a), de minister licht het slachtoffer in (51ac, 257d), betekening (36e, 36g), benadeelde partij (361), stukken bij de Hoge Raad (434), geweld door ambtenaren (511aa), de rechter over de tenuitvoerlegging (6:6:1), slachtoffer bij tbs-verlenging (6:6:13, 6:6:15), herstelde verwijzingen (495, 5.3.16, 5.4.10) | 2025, 124; 2021, 220 |
| 1 januari 2026 | zaken verenigen bij een andere rechtbank (6, 70, 282b, 419a), functioneel parket (2, 9), voorlopige hechtenis (67), wraking (513, 515, 518) | 2025, 333 |
| 1 juli 2026 | opnamen van de zitting vervallen (559, 562, 564, 566, 568, 569), hulpofficier (570), mediation (573, 574a) | 2026, 49 |
| 1 januari 2027 | spreekrecht bij conversiehandelingen (51e); nog niet in het Basiswettenbestand | 2026, 294 |

**Overgangsrecht.** Geen van deze wetten regelt het voor dit wetboek, ook niet voor zaken die al liepen. Oude regels zijn daarom niet bewaard. Of een veroordeling voor een
overtreding van vóór 1 juli 2024 ook recht geeft op het voorschot van art. 6:4:2 lid 7, zegt de wet niet.

**Vervallen.** Art. 559, 562, 564, 566 en 568 lieten een opname van de zitting toe met een verkort proces-verbaal in plaats van een volledig. Die inhoud staat nergens anders:
de wetgever wilde deze proef niet verlengen (Kamerstukken 36 784, nr. 3). Opnamen van de opsporing en als bewijs bleven (art. 560, 561, 563, 565, 567).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`Boek1/Vervolging.lean`](Boek1/Vervolging.lean) | 1–20, 32 | strafvordering in het algemeen |
| [`Boek1/Raadkamer.lean`](Boek1/Raadkamer.lean) | 21–25 | behandeling door de raadkamer |
| [`Boek1/Verdachte.lean`](Boek1/Verdachte.lean) | 27–29f | de verdachte |
| [`Boek1/Processtukken.lean`](Boek1/Processtukken.lean) | 30–34 | kennisneming van processtukken |
| [`Boek1/Mededelingen.lean`](Boek1/Mededelingen.lean) | 36a–36n | kennisgeving van gerechtelijke mededelingen |
| [`Boek1/Raadsman.lean`](Boek1/Raadsman.lean) | 28, 37–48 | de raadsman |
| [`Boek1/Slachtoffer.lean`](Boek1/Slachtoffer.lean) | 51a–51h | het slachtoffer |
| [`Boek1/Deskundige.lean`](Boek1/Deskundige.lean) | 51i–51m | de deskundige |
| [`Boek1/Aanhouding.lean`](Boek1/Aanhouding.lean) | 52–62a, 76, 136 | aanhouding en inverzekeringstelling |
| [`Boek1/VoorlopigeHechtenis.lean`](Boek1/VoorlopigeHechtenis.lean) | 67 | misdrijven met voorlopige hechtenis |
| [`Boek1/Voorarrest.lean`](Boek1/Voorarrest.lean) | 56a–58, 63–79 | voorlopige hechtenis |
| [`Boek1/SchorsingVoorlopigeHechtenis.lean`](Boek1/SchorsingVoorlopigeHechtenis.lean) | 80–88 | schorsing van de voorlopige hechtenis |
| [`Boek1/Beslag.lean`](Boek1/Beslag.lean) | 94–114 | inbeslagneming |
| [`Boek1/Beslagbeheer.lean`](Boek1/Beslagbeheer.lean) | 116–119a | teruggave en bewaring van beslag |
| [`Boek1/Gegevensvastlegging.lean`](Boek1/Gegevensvastlegging.lean) | 124–126fa | gegevens vastleggen, onderzoek aan en in een computer, strafrechtelijk financieel onderzoek |
| [`Boek1/Ontoegankelijkmaking.lean`](Boek1/Ontoegankelijkmaking.lean) | 125o–125p | gegevens ontoegankelijk maken |
| [`Boek1/BijzondereOpsporing.lean`](Boek1/BijzondereOpsporing.lean) | 126g–126ui, 126za–126zsa | bijzondere bevoegdheden tot opsporing |
| [`Boek1/OpsporingGemeenschappelijk.lean`](Boek1/OpsporingGemeenschappelijk.lean) | 126v–126z, 126zt–126jj | burgerinfiltratie, voegen en vernietigen van gegevens, verkennend onderzoek, kentekens |
| [`Boek1/Uitdrukkingen.lean`](Boek1/Uitdrukkingen.lean) | 67, 127–138h | betekenis van uitdrukkingen |
| [`Boek1/UitdrukkingenStrafrecht.lean`](Boek1/UitdrukkingenStrafrecht.lean) | 129, 136b, 138d | begrippen uit het Wetboek van Strafrecht |
| [`Boek1/Opsporingsambtenaren.lean`](Boek1/Opsporingsambtenaren.lean) | 141–142 | opsporingsambtenaren |
| [`Boek1/Samenhang.lean`](Boek1/Samenhang.lean) | 67 | stellingen over dit wetboek naast heel Boek 2 Sr |
| [`Boek2/Opsporing.lean`](Boek2/Opsporing.lean) | 140–151, 156–159, 187d | het opsporingsonderzoek |
| [`Boek2/DnaOnderzoek.lean`](Boek2/DnaOnderzoek.lean) | 151a–151i, 177b, 195a–195g | DNA-onderzoek en onderzoek naar besmetting |
| [`Boek2/Procesverbaal.lean`](Boek2/Procesverbaal.lean) | 152–153 | het proces-verbaal |
| [`Boek2/Aangifte.lean`](Boek2/Aangifte.lean) | 160–167a | aangifte, klacht en vervolging |
| [`Boek2/RechterCommissaris.lean`](Boek2/RechterCommissaris.lean) | 170–195, 196–214, 227–241c | de rechter-commissaris |
| [`Boek2/Getuigen.lean`](Boek2/Getuigen.lean) | 210–226f, 226m–226s | het verhoor van getuigen |
| [`Boek2/Toezegging.lean`](Boek2/Toezegging.lean) | 226g–226l | afspraken met getuigen en getuigenbescherming |
| [`Boek2/VerdereVervolging.lean`](Boek2/VerdereVervolging.lean) | 242–256 | beslissingen omtrent verdere vervolging |
| [`Boek2/Strafbeschikking.lean`](Boek2/Strafbeschikking.lean) | 257a, 257e | strafbeschikking en verzet |
| [`Boek2/Strafbeschikkingsprocedure.lean`](Boek2/Strafbeschikkingsprocedure.lean) | 257a–257h | aanwijzingen, waarborgen, uitreiking en verzet |
| [`Boek2/Dagvaarding.lean`](Boek2/Dagvaarding.lean) | 258–267, 303 | de zaak aanhangig maken, verplicht verschijnen |
| [`Boek2/Terechtzitting.lean`](Boek2/Terechtzitting.lean) | 268–335 | het onderzoek op de terechtzitting |
| [`Boek2/Bewijs.lean`](Boek2/Bewijs.lean) | 338–344a, 360 | bewijs |
| [`Boek2/Uitspraak.lean`](Boek2/Uitspraak.lean) | 345–365c | beraadslaging en uitspraak |
| [`Boek2/Vonnismededeling.lean`](Boek2/Vonnismededeling.lean) | 366–366b | de mededeling van het vonnis |
| [`Boek2/Politierechter.lean`](Boek2/Politierechter.lean) | 367–381, 391–398, 425 | de politierechter |
| [`Boek2/Kantonrechter.lean`](Boek2/Kantonrechter.lean) | 382–393, 398 | de kantonrechter |
| [`Boek3/HogerBeroep.lean`](Boek3/HogerBeroep.lean) | 404–427, 432 | hoger beroep van uitspraken, verenigen bij een ander hof |
| [`Boek3/Rechtsmiddelen.lean`](Boek3/Rechtsmiddelen.lean) | 408, 432 | rechtsmiddelen en onherroepelijkheid |
| [`Boek3/Cassatie.lean`](Boek3/Cassatie.lean) | 427–444, 456 | cassatie |
| [`Boek3/Beschikkingen.lean`](Boek3/Beschikkingen.lean) | 445–448 | beroep van beschikkingen en bezwaarschriften |
| [`Boek3/Aanwenden.lean`](Boek3/Aanwenden.lean) | 449–455 | rechtsmiddelen instellen, intrekken en afstand |
| [`Boek3/Herziening.lean`](Boek3/Herziening.lean) | 457–482i | herziening |
| [`Boek4/HogeRaadEnRechtsmacht.lean`](Boek4/HogeRaadEnRechtsmacht.lean) | 484–485, 510–511, 525–528 | Hoge Raad in eerste aanleg, rechterlijke ambtenaren, rechtsmacht en rechtspersonen |
| [`Boek4/Leeftijdsgrens.lean`](Boek4/Leeftijdsgrens.lean) | 486 | de ondergrens van twaalf jaar |
| [`Boek4/Jeugdigen.lean`](Boek4/Jeugdigen.lean) | 487–509d | jeugdigen en verdachten met een stoornis |
| [`Boek4/ObservatieTbs.lean`](Boek4/ObservatieTbs.lean) | 509f–509i bis | terbeschikkingstelling en psychiatrisch ziekenhuis |
| [`Boek4/Gedragsaanwijzing.lean`](Boek4/Gedragsaanwijzing.lean) | 509hh | gedragsaanwijzing ter beëindiging van ernstige overlast |
| [`Boek4/Geweldsonderzoek.lean`](Boek4/Geweldsonderzoek.lean) | 511a–511ac | onderzoek naar gebruik van geweld door ambtenaren |
| [`Boek4/Ontneming.lean`](Boek4/Ontneming.lean) | 511b–511i | ontneming van wederrechtelijk verkregen voordeel |
| [`Boek4/Wraking.lean`](Boek4/Wraking.lean) | 512–518 | wraking en verschoning van rechters |
| [`Boek4/Schadevergoeding.lean`](Boek4/Schadevergoeding.lean) | 529–539 | schadevergoeding en andere kosten |
| [`Boek4/Buitengaats.lean`](Boek4/Buitengaats.lean) | 539a–539w | strafvordering buiten het rechtsgebied van een rechtbank |
| [`Boek4/OpenbareOrde.lean`](Boek4/OpenbareOrde.lean) | 540–551a | rechterlijke bevelen voor de openbare orde en ontruiming |
| [`Boek4/ToegangHandelaar.lean`](Boek4/ToegangHandelaar.lean) | 552 | toegang tot plaatsen van een handelaar |
| [`Boek4/Beklag.lean`](Boek4/Beklag.lean) | 552a–552g | beklag |
| [`Boek4/Innovatie.lean`](Boek4/Innovatie.lean) | 553–575 | innovatie van verschillende onderwerpen |
| [`Boek5/Rechtshulp.lean`](Boek5/Rechtshulp.lean) | 5.1.1–5.2.5, 5.3.15 | internationale rechtshulp en onderzoeksteams |
| [`Boek5/OverdrachtVervolging.lean`](Boek5/OverdrachtVervolging.lean) | 5.3.1–5.3.22 | overdracht en overname van strafvervolging |
| [`Boek5/Onderzoeksbevel.lean`](Boek5/Onderzoeksbevel.lean) | 5.4.1–5.4.31 | het Europees onderzoeksbevel |
| [`Boek5/Bevriezing.lean`](Boek5/Bevriezing.lean) | 5.5.1–5.5.19 | het Europees bevriezingsbevel |
| [`Boek5/Toezichtbeslissing.lean`](Boek5/Toezichtbeslissing.lean) | 5.7.1–5.7.20 | toezicht als alternatief voor voorlopige hechtenis in de EU |
| [`Boek5/Beschermingsbevel.lean`](Boek5/Beschermingsbevel.lean) | 5.8.1–5.8.17 | het Europees beschermingsbevel |
| [`Boek6/Algemeen.lean`](Boek6/Algemeen.lean) | 6:1:1–6:1:15, 6:1:21–6:1:25 | algemene bepalingen |
| [`Boek6/Tenuitvoerlegging.lean`](Boek6/Tenuitvoerlegging.lean) | 6:1:16–6:1:17, 6:6:21 | wanneer een beslissing uitvoerbaar is |
| [`Boek6/Invrijheidstelling.lean`](Boek6/Invrijheidstelling.lean) | 6:1:18–6:1:20, 6:2:1–6:2:14, 6:6:8–6:6:9 | vrijheidsstraffen, voorwaardelijke invrijheidstelling en proeftijd |
| [`Boek6/TbsEnIsd.lean`](Boek6/TbsEnIsd.lean) | 6:2:16–6:2:21, 6:6:10–6:6:18 | terbeschikkingstelling en stelselmatige daders |
| [`Boek6/Taakstraf.lean`](Boek6/Taakstraf.lean) | 6:3:1–6:3:15 | taakstraffen, aanwijzingen en toezicht |
| [`Boek6/Geldsancties.lean`](Boek6/Geldsancties.lean) | 6:4:1–6:5:3, 6:6:24–6:6:27 | geldelijke en bijkomende straffen |
| [`Boek6/Rechter.lean`](Boek6/Rechter.lean) | 6:6:1–6:6:7, 6:6:19–6:6:23f | de rechter over de tenuitvoerlegging |
| [`Boek6/JeugdTenuitvoerlegging.lean`](Boek6/JeugdTenuitvoerlegging.lean) | 6:2:22, 6:6:28–6:6:37 | jeugd |
| [`Boek6/Gratie.lean`](Boek6/Gratie.lean) | 6:7:1–6:7:8 | gratie |
| [`Samenhang/Wraking.lean`](Samenhang/Wraking.lean) | 513, 515 | wraking naast de Awb |
| [`Samenhang/Opiumwet.lean`](Samenhang/Opiumwet.lean) | 67 | voorlopige hechtenis bij drugsmisdrijven |
| [`Samenhang/Verschijningsplicht.lean`](Samenhang/Verschijningsplicht.lean) | 258a | de verschijningsplicht naast Boek 2 Sr |
| [`Samenhang/Naasten.lean`](Samenhang/Naasten.lean) | 51f | naasten met een vordering volgens art. 6:107 en 6:108 BW |
| [`Samenhang/Strafrechtsketendatabank.lean`](Samenhang/Strafrechtsketendatabank.lean) | 27b | inzage in de databank naast de Wet justitiële en strafvorderlijke gegevens |

## Hoe de regels zijn vastgelegd

- **Bevoegdheden.** Een bevel of machtiging is een structuur met wat de wet eist: het feit, wie beveelt, de grond, de duur en de machtiging. Een
  functie zoals `toegestaan` of `rechtmatig` zegt of het aan het artikel voldoet. Voor de bijzondere opsporing staat dat in één tabel
  (`Opsporingsbevoegdheid.eisen`), per bevoegdheid en per regime.
- **Termijnen.** In dagnummers, bij aanhouding en verhoor in minuten. Waar de Algemene termijnenwet geldt, schuift een laatste dag in het
  weekeinde of op een feestdag op.
- **Bewijs.** `Boek2/Bewijs.lean` rekent met bewijsmiddelen en hun bron. Of de rechter overtuigd is, is invoer.
- **Oordelen.** Open normen zoals "ernstige bezwaren", "het belang van het onderzoek" en "redelijkerwijs" zijn invoer, net als de feiten.

## Gekozen lezingen

- **Maand en jaar.** Een maand telt dertig dagen (art. 136). Een jaar loopt van datum tot datum als de begindag bekend is
  (94d, 552a, 6:4:18 en 6:6:26); waar een regel alleen een aantal dagen krijgt, telt een jaar 365 dagen; bij de duur van een straf of maatregel 360, zoals bij het
  [Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md).
- **Onherroepelijk.** De wet omschrijft dat niet. Hier: er staat geen gewoon rechtsmiddel meer open en er loopt er geen (art. 6:1:16 lid 1, 257e en 257f).
- **"Ten minste zoveel dagen" vóór de zitting.** Dat zijn volle dagen tussen de betekening en de zitting (art. 265, 370, 398).
- **"En" gelezen als "of".** In art. 51h lid 2, 151da lid 3 en 195g lid 3.
- **Beklag na een strafbeschikking (art. 12k lid 2).** De termijn loopt niet zolang de strafbeschikking niet volledig is uitgevoerd. De andere lezing wacht
  tot vaststaat dat dat niet meer gebeurt.
- **Contact met de raadsman beperken (art. 46).** Hoogstens zes dagen, zonder verschuiving naar een werkdag.
- **Doorzoeken voor ontneming (art. 126c lid 2).** De machtiging is voor elke doorzoeking nodig.
- **Beschermingsbevel (art. 5.8.4).** De beslistermijn begint opnieuw als ontbrekende gegevens zijn aangevuld.
- **Boete innen (art. 6:4:3).** De verwijzingen in lid 4 en 5 zijn gelezen als lid 3 en 4.
- **Proeftijd verlengen (art. 6:6:19).** Het maximum van art. 14b Sr begrenst de verlenging, niet het totaal. De andere lezing houdt de som binnen het maximum.
- **Jeugddetentie voor een maatregel (art. 6:6:35).** De afronding volgt die van art. 6:3:10.
- **Schorsing na uitstel (art. 278 lid 5).** De verwijzing is gelezen als lid 3 en 4; naar de letter staan er lid 2 en 3.
- **Gewraakte rechter (art. 513 lid 5).** Hij onthoudt zich na elk verzoek; een andere lezing beperkt dat tot een verzoek op de zitting.
- **"181, eerste en tweede lid" (art. 258a lid 1).** Dat zijn onderdeel 1° en 2°.
- **"350d351" (art. 67 lid 1 onder b).** Dat zijn art. 350d en 351.

## Koppelingen

- Het Wetboek van Strafrecht rekent met de tenuitvoerlegging (Boek 6), het beklag over niet vervolgen, de kroongetuige, de gedragsaanwijzing en de
  leeftijdsgrens van twaalf jaar.
- De Grondwet toetst het openen van brieven, tappen, de voorgeleiding en de strafbeschikking aan dit wetboek (`art13_strafvordering`, `art113_strafbeschikking`).
- Art. 382 rekent met de [Opiumwet](../Opiumwet/README.md): van de drugszaken gaat alleen die van art. 10b lid 1 naar de kantonrechter (`art382_opiumwet`).
- De Wet op de economische delicten gebruikt de dagvaarding, de politierechter, het beslag en de schadevergoeding; de Awb het beklag en het proces-verbaal;
  de Gemeentewet de gedragsaanwijzing.
- Art. 552 geeft toegang tot een handelaar als bedoeld in de [APV Nissewaard](../../Gemeente/Nissewaard/APVNissewaard2020/README.md); art. 67 bepaalt mee over het
  [Alcoholbesluit](../Alcoholbesluit/README.md) en art. 141 en 142 over het [Besluit buitengewoon opsporingsambtenaar](../BesluitBuitengewoonOpsporingsambtenaar/README.md).
- Modules die het Wetboek van Strafrecht zelf nodig heeft, steunen alleen op `Straffen`, `Strafmaat` en `Artikelnummer` daarvan. Zo ontstaat er geen kring.

## Wat zonder regel bleef

- **Art. 11** is vervallen. Het nummer staat nog in `bron/artikelen.txt`.
- **Art. 6:2:15** (waar tbs-gestelden worden verpleegd) staat wel in de tekst, maar geldt niet: het heeft geen datum van inwerkingtreding. Alle andere nieuwe en gewijzigde
  artikelen gelden.
- **"(Gereserveerd)"** in `bron/artikelen.txt` is titel 6 van Boek 5, die leeg is.
- Andere vervallen artikelen staan niet in `bron/artikelen.txt`. Ook titel I van Boek 3 en titel IIC en XI van Boek 4 zijn leeg.
- De inhoud van algemene maatregelen van bestuur waarnaar het wetboek verwijst. Of daaraan is voldaan, is invoer. `lake exe wetgeving nodig WetboekVanStrafvordering`
  toont welke bepalingen uit andere wetten nog ontbreken.
