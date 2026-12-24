# Burgerlijk Wetboek

BWBR0005288, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0005288/2024-02-09).

## Uitgewerkt

- Bronnen (BWB-repository, geldend op 9 februari 2024): Boek 1 BWBR0002656 (toestand 1-1-2024; voor "ontzetting" ook 1-11-2014), Boek 2 BWBR0003045 (1-1-2024), Boek 3 BWBR0005291 (25-6-2023), Boek 5 BWBR0005288 (1-1-2024), Boek 7 BWBR0005290 (1-1-2024), Boek 7A BWBR0006000 (1-1-2019).
- Zaak, onroerend en roerend (3:2, 3:2a, 3:3) in `Boek3/Zaken.lean`: `art3_2_zaak`, `art3_3_onroerend`, `art3_3_lid2_roerend`.
- `Boek1/CurateleEnGezag.lean`: `staatOnderCuratele` voor 3:7 lid 1 a, `ontzet_letterlijk` en `ontzet_ruim` voor 3:7 lid 1 b. `art3_3_onroerend` en `rechtsgrondVanZeggenschap` voor 3:6 lid 2 j en 3:22 lid 1.
- `Boek1/Naamgebruik.lean` (1:9) en `Boek1/BeedigdeVerklaring.lean` (1:45) voor de [Wet BRP](../WetBasisregistratiePersonen/README.md); `Boek1/Minderjarigheid.lean` (1:233) voor de [Wet tijdelijk huisverbod](../WetTijdelijkHuisverbod/README.md).
- `Boek3/Rechtsvorderingen.lean` (3:296 lid 1, veroordeling tot nakoming) en `Boek6/OnrechtmatigeDaad.lean` (6:162) voor de [zaak over consulaire bijstand in Gaza](../../../Rechtspraak/RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md). Boek 6: BWBR0005289, toestand 1-1-2024.

## Boek 1: personen- en familierecht

Elk artikel van Boek 1 dat op de peildatum gold, heeft een regel. Toestand 1 januari 2024 van BWBR0002656. Alle bestanden staan in `Boek1/`.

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

### Verwijzingen naar boeken die nog niet zijn uitgewerkt

Deze staan in de docstring bij het artikel en zijn te koppelen zodra het andere boek er is.

| Boek | Bepaling | Nodig voor |
|---|---|---|
| 2 | 2:10, titel 9, 2:24b, 2:393, 2:396 | 1:383, 1:435, 1:452 |
| 3 | 3:15i | 1:383, 1:435, 1:452 |
| 3 | 3:50, 3:51, 3:52, 3:56 | 1:88–1:90, 1:375 |
| 3 | titel 3 (volmacht) | 1:442 |
| 3 | titel 7 (3:170, 3:181, 3:183, 3:190, 3:191, 3:195–3:200) | 1:97–1:102, 1:135, 1:441 |
| 3 | titel 8 (vruchtgebruik) | 1:253l |
| 4 | 4:29, 4:30, 4:34–4:38, 4:63–4:92, 4:126 | 1:94, 1:133 |
| 4 | titel 5 afdeling 7, titel 6 afdeling 3 | 1:12, 1:108 |
| 6 | 6:172, 6:227a | 1:442, 1:455; 1:15 |
| 7 | 7:84, 7:182, titel 7 (opdracht en behandelingsovereenkomst) | 1:88–1:90; 1:12; 1:453 |

## Interpretatiekeuzes

- "in de gemeente Nissewaard gevestigd" (5:13 lid 3 c) is gelezen als statutaire zetel (2:27 lid 4 a, 2:286 lid 4 d), niet als feitelijk adres.
