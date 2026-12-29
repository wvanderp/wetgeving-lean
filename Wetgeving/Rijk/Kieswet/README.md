# Kieswet

BWBR0004627, toestand van 2026-10-01, [brontekst](https://wetten.overheid.nl/BWBR0004627/2026-10-01).

De hoofdstukken van de Kieswet hebben letters: de map `HP` bevat hoofdstuk P. De regels voor het Europees Parlement, het kiescollege voor niet-ingezetenen en de openbare lichamen (hoofdstuk Y, Pa en Ya) staan bij het onderwerp waarvan zij afwijken.

## Uitgewerkt

- [HA/Begrippen.lean](HA/Begrippen.lean): de vertegenwoordigende organen (`Vertegenwoordiging`), het publicatieblad en de centraal stembureaus.
- [HA/Kiesraad.lean](HA/Kiesraad.lean): de Kiesraad (art. A 2–A 16): wie de uitslag vaststelt en wie toezicht houdt, de procesaanwijzing aan een stembureau, en het oordeel dat een nieuwe stemming nodig is.
- [HB/Kiesrecht.lean](HB/Kiesrecht.lean): wie mag stemmen, voor elk orgaan: art. B 1–B 6, Pa 2, Y 3, Ya 14 en Ya 22. Het verblijfsrecht komt uit art. 8 [Vreemdelingenwet 2000](../Vreemdelingenwet2000/README.md), het vermoeden van woonplaats uit de [Wet basisregistratie personen](../WetBasisregistratiePersonen/README.md).
- [HC/Zittingsduur.lean](HC/Zittingsduur.lean): zittingsduur, dag van kandidaatstelling, stemming en aftreden, met de verschuiving van art. Z 12. Bewezen: tussen stemming en aftreden liggen in een gewoon jaar altijd veertien dagen.
- [HC/Termijnen.lean](HC/Termijnen.lean): de andere termijnen rond een verkiezing, met als voorbeeld de raadsverkiezing van 18 maart 2026.
- [HD/Registratie.lean](HD/Registratie.lean): de registratie als kiezer en de rechtsbescherming van art. D 8.
- [HE/Stembureaus.lean](HE/Stembureaus.lean): de tabel met twintig kieskringen (`art_E1_kieskring`) en wie lid van een stembureau kan zijn.
- [HE/Uitslagprogrammatuur.lean](HE/Uitslagprogrammatuur.lean): de programmatuur waarmee de uitslag wordt berekend (hoofdstuk Ea): wie haar maakt, toetst, gebruikt en stilzet, en wanneer het zonder gaat.
- [HG/Aanduiding.lean](HG/Aanduiding.lean): registratie van de aanduiding en het logo van een partij, en de doorwerking naar andere verkiezingen.
- [HH/Kandidatenlijst.lean](HH/Kandidatenlijst.lean): ondersteuningsverklaringen, het hoogste aantal kandidaten en de waarborgsom (hoofdstuk H en R).
- [HI/Onderzoek.lean](HI/Onderzoek.lean): schrappen van kandidaten, ongeldige lijsten, herstel van verzuimen en de nummering (hoofdstuk I en S). Bewezen is welke gebreken niet te herstellen zijn.
- [HJ/Stemming.lean](HJ/Stemming.lean) en [HJ/Briefstemmen.lean](HJ/Briefstemmen.lean): openingstijden, toelating in het stemlokaal, kiezerspas, volmacht en stemmen per brief (hoofdstuk J–M). [HJ/Volmachtgever.lean](HJ/Volmachtgever.lean): de volmachtgever wijst zelf iemand aan en zegt wat die moet stemmen (art. L 2).
- [HN/Stemopneming.lean](HN/Stemopneming.lean): geldige, blanco en ongeldige stemmen, het telverschil en wanneer opnieuw wordt geteld (hoofdstuk N–P § 1).
- [HN/Programmatuur.lean](HN/Programmatuur.lean): invoeren met twee mensen, controleren, papier boven bestand, onderzoek door het centraal stembureau en openbaarmaking (delen van hoofdstuk Na, O, P en U). [HN/Modellen.lean](HN/Modellen.lean): voor welke stukken de Kiesraad sinds 2026 het model vaststelt.
- [HP/Zetelverdeling.lean](HP/Zetelverdeling.lean): `zetelverdeling orgaan zetels lijsten` rekent art. P 5–P 10 en U 7–U 10 uit. Bewezen: er worden nooit meer zetels verdeeld dan er zijn (`zetels_som`).
- [HP/Kandidaten.lean](HP/Kandidaten.lean): voorkeurstemmen, de toewijzing aan kandidaten en de rangschikking (art. P 12–P 19a en U 15).
- [HU/EersteKamer.lean](HU/EersteKamer.lean): stemmen in de Staten, de stemwaarde en het gewogen stemcijfer (hoofdstuk T, U en Ua).
- [HV/Opvolging.lean](HV/Opvolging.lean): aannemen en toelaten, opvolging, einde van het lidmaatschap en tijdelijke vervanging (hoofdstuk V, W en X).
- [HY/EuropeesParlement.lean](HY/EuropeesParlement.lean): wie lid kan zijn van het Europees Parlement.
- [HY/Epidemie.lean](HY/Epidemie.lean): verkiezingen tijdens een epidemie (hoofdstuk Yb). Deze regels staan in de wet, maar werken pas na een koninklijk besluit.
- [HZ/Strafbepalingen.lean](HZ/Strafbepalingen.lean): de straffen, met de boetebedragen uit het [Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md), en de uitzonderingen op de AVG. [HZ/RonselenTot2026.lean](HZ/RonselenTot2026.lean): de oude straf op ronselen, die nog geldt voor feiten van vóór 1 januari 2026 (art. 1 Wetboek van Strafrecht).
- [Samenhang/Grondwet.lean](Samenhang/Grondwet.lean): bewijzen dat art. B 1, B 2, B 5 en Pa 2 dezelfde mensen aanwijzen als art. 54, 55 en 129 van de [Grondwet](../Grondwet/README.md), en dat art. B 3 en Ya 14 binnen art. 130 blijven. Voor het kiescollege op Bonaire, Sint Eustatius en Saba geldt hetzelfde met art. 132a. `Persoon.alsKiezer` leest één persoon voor beide wetten. Voorwaarde: de strafrechter mocht de ontzetting uitspreken. Hoeveel leden een gewoon stembureau heeft, laat de wet aan een besluit (art. 59 Grondwet).
- [Samenhang/GrondwetKamers.lean](Samenhang/GrondwetKamers.lean): de kiesdrempel van art. P 7 lid 2 is een grens als bedoeld in art. 53 lid 1 [Grondwet](../Grondwet/README.md), art. V 4 begrenst wat een kamer volgens art. 58 beslist, en art. X 10 vervangt een ziek Kamerlid (art. 57a) pas bij acht weken.
- [Samenhang/Gemeentewet.lean](Samenhang/Gemeentewet.lean): de regels voor raden met minder dan negentien zetels gelden precies in gemeenten tot en met 20.000 inwoners (art. 8 [Gemeentewet](../Gemeentewet/README.md)), en art. W 2 naast art. 11 Gemeentewet.
- [Samenhang/Zittingsduur.lean](Samenhang/Zittingsduur.lean): na een ontbinding blijft de dag van aftreden van art. C 2, C 3 en Q 2 binnen art. 64 lid 4 Grondwet. Voor de Tweede Kamer is dat nagerekend voor elke zittingsdag van 2023 tot en met 2026, niet algemeen bewezen.
- [Samenhang/Comptabiliteitswet.lean](Samenhang/Comptabiliteitswet.lean): de Kiesraad is een college van de [Comptabiliteitswet 2016](../Comptabiliteitswet2016/README.md) en handelt voor zijn taak zelf namens de Staat; art. A 8 lid 3 wijst alleen voor arbeidsovereenkomsten de voorzitter aan.

### Wat er sinds 2023 veranderde

| Sinds | Wet | Wat |
|---|---|---|
| 12 februari 2025 | Stb. 2024, 391 | herstel van fouten; opvolging en rangschikking in de kiescolleges |
| 1 augustus 2025 | Stb. 2024, 92 | uitslagprogrammatuur: hoofdstuk Ea, art. Z 2a |
| 1 januari 2026 | Stb. 2025, 270 | taken en toezicht van de Kiesraad: art. A 3–A 16, modellen |
| 1 januari 2026 | Stb. 2025, 271 | stemmen op bijzondere plaatsen (art. J 1a) en bij een epidemie (hoofdstuk Yb) |
| 1 januari 2026 | Stb. 2025, 272 | ronselen is een misdrijf (art. L 2, Z 8 en Z 11) |
| 1 oktober 2026 | Stb. 2026, 180 | vermiste identiteitskaart (art. J 24) |

Geen van deze wetten heeft eigen overgangsrecht. Alleen bij ronselen telt de oude regel nog, door art. 1 Wetboek van Strafrecht. Alle nieuwe artikelen gelden al; geen ervan is tijdelijk of een proef. Vervroegd stemmen (Kamerstukken 36 047) staat niet in de wet.

### Getoetst aan echte uitslagen

Lean bewijst dat de regels deze uitkomsten geven. De cijfers komen van Wikipedia, niet uit de processen-verbaal van de Kiesraad.

- Tweede Kamer, [22 november 2023](https://nl.wikipedia.org/wiki/Tweede_Kamerverkiezingen_2023): alle 150 zetels (`tweedeKamer2023_uitslag`).
- Eerste Kamer, [30 mei 2023](https://nl.wikipedia.org/wiki/Eerste_Kamerverkiezingen_2023): alle 75 zetels (`eersteKamer2023_uitslag`) en de stemwaarde van de twaalf provincies, Bonaire, Sint Eustatius, Saba en het kiescollege voor niet-ingezetenen.

De regels voor raden met minder dan negentien zetels en de toewijzing aan kandidaten zijn alleen met verzonnen voorbeelden getoetst.

## Interpretatiekeuzes

- **Oordeel van de Kiesraad, art. A 14.** De wet zegt niet wat het orgaan met het oordeel over een nieuwe stemming moet doen. Hier beslist het orgaan zelf, naar art. V 4 en V 6.
- **Hoofdstembureau en programmatuur, art. Ea 1 en Ea 6.** Voor het hoofdstembureau zorgt hier het college dat het instelde voor de apparatuur. Art. Ea 1 noemt dat college niet.
- **Verplaatsen bij een epidemie, art. Yb 8.** "Tot een dag voor de dag van de stemming" is hier: de dag ervoor kan het nog.
- **Loting.** De wet laat gelijke standen aan het lot. Een functie geeft elke lijst of persoon een lotnummer; het laagste wint. Zonder opgave wint wie het eerst staat.
- **Laatste zetel, art. P 16 lid 2.** Vervallen moet de zetel die "het laatst was toegewezen". Hier is dat de laatste restzetel op een lijst die nog een vrije zetel heeft. Kreeg geen lijst een restzetel, dan wijst de wet geen zetel aan en is de uitkomst `none`.
- **Voorkeurdrempel in het kiescollege van een openbaar lichaam.** Art. Ya 29a leest alleen in art. P 15 lid 1 50% in plaats van 25%. Art. P 19 lid 2 en W 1 lid 3 noemt het niet. Hier geldt 50% overal. Letterlijk zou bij rangschikking en opvolging 25% gelden.
- **Opvolging uit een lijstengroep, art. W 1 lid 3.** Een kandidaat op een andere lijst van de groep met genoeg voorkeurstemmen gaat voor, ook als iemand op de eigen lijst meer stemmen heeft.
- **Dubbele ondersteuning, art. I 2 lid 1 onder a.** Wie twee verklaringen tekent, telt bij geen enkele lijst mee. De alternatieve lezing laat de eerste verklaring gelden.
- **Briefstem op alleen een lijst, art. N 26 lid 4.** Onderdeel a en b staan zonder voegwoord onder elkaar. Hier gelden ze allebei: alleen de lijst is ingekleurd, en bijschrijvingen wijzen niet op een ander.
- **Volgorde bij art. Y 35a en Y 35c.** Die artikelen zeggen niet wanneer deze kandidaten worden geschrapt. Hier gebeurt dat vóór het maximum van art. I 6 lid 1 onder i.
- **Geen gemachtigde, art. Pa 13.** Wie bij het kiescollege voor niet-ingezetenen kiest voor elektronische berichten, wordt niet geschrapt omdat een gemachtigde ontbreekt, al past de wet art. I 6 niet aan.
- **Vijfde dag, art. J 8, K 3 en L 7.** Sinds 2025 moet een schriftelijk verzoek "op de vijfde dag" voor de stemming zijn ontvangen, zonder "uiterlijk". Hier blijft dat een uiterste dag.
- **Mobiel stembureau, art. J 4a lid 2.** Dat lid noemt geen grens voor de zittingstijden. Hier sluit ook een mobiel stembureau uiterlijk om negen uur, naar art. J 1 lid 2.
- **Teldag van het kiescollege, art. Ua 4 lid 2.** "De dag van de stemming" is hier die voor het kiescollege, niet die voor de Eerste Kamer.
- **Vervroegde kandidaatstelling, art. F 1 lid 3.** Zie [HC/Zittingsduur.lean](HC/Zittingsduur.lean).

## Niet uitgewerkt

- Wat het Kiesbesluit, de Kiesregeling en andere lagere regels bepalen, zoals het aantal leden van een stembureau, de beslistermijnen bij registratie en de modellen.
- Werkinstructies: inrichting van het stemlokaal, stembussen, verzegeling, vervoer, processen-verbaal, openbaarmaking, bewaren en vernietigen (een groot deel van hoofdstuk N, Na, O en P § 1). Van de artikelen die sinds 2023 wijzigden zijn dat J 18, N 15 en N 24.
- Kleine wijzigingen zonder eigen regel: art. O 21, P 1h en P 1j (het nationaal briefstembureau en het hoofdstembureau volgen de regels voor het gemeentelijk stembureau), Pa 15 (de zitting voor het kiescollege), Xa 2 (elektronische kennisgeving) en Y 22a (het stembiljet voor het Europees Parlement).
- De voorschriften en protocollen van de Kiesraad over de programmatuur, en het plan voor samenwerking van art. A 11 lid 2.
- Of er nu een koninklijk besluit volgens art. Yb 1 is.
- De rechtsgang bij het Gemeenschappelijk Hof (art. Ya 40–Ya 46) en de digitale zittingen van hoofdstuk Pa.
- De vereisten voor het lidmaatschap en de onverenigbare betrekkingen: die staan in de Grondwet, Provinciewet, Waterschapswet en Gemeentewet. Hun uitkomst is hier invoer; de [Provinciewet](../Provinciewet/Samenhang/Kieswet.lean) en de Gemeentewet bewijzen in hun `Samenhang/` hoe zij op deze wet aansluiten. Alleen art. Y 4 rekent met de Grondwet zelf (`art56_kanLidZijn`).
- `lake exe wetgeving dekking Kieswet` geeft de stand per artikel. Een artikel telt daar mee zodra een deel ervan in Lean staat.
