# Burgerlijk Wetboek

BWBR0005288, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0005288/2024-02-09).

## Uitgewerkt

- Bronnen (BWB-repository, geldend op 9 februari 2024): Boek 1 BWBR0002656 (toestand 1-1-2024; voor "ontzetting" ook 1-11-2014), Boek 2 BWBR0003045 (1-1-2024), Boek 3 BWBR0005291 (25-6-2023), Boek 5 BWBR0005288 (1-1-2024), Boek 7 BWBR0005290 (1-1-2024), Boek 7A BWBR0006000 (1-1-2019).
- Zaak, onroerend en roerend (3:2, 3:2a, 3:3) in `Boek3/Zaken.lean`: `art3_2_zaak`, `art3_3_onroerend`, `art3_3_lid2_roerend`.
- `Boek1/CurateleEnGezag.lean`: `staatOnderCuratele` voor 3:7 lid 1 a, `ontzet_letterlijk` en `ontzet_ruim` voor 3:7 lid 1 b. `art3_3_onroerend` en `rechtsgrondVanZeggenschap` voor 3:6 lid 2 j en 3:22 lid 1.
- `Boek1/Naamgebruik.lean` (1:9) en `Boek1/BeedigdeVerklaring.lean` (1:45) voor de [Wet BRP](../WetBasisregistratiePersonen/README.md); `Boek1/Minderjarigheid.lean` (1:233) voor de [Wet tijdelijk huisverbod](../WetTijdelijkHuisverbod/README.md).
- `Boek3/Rechtsvorderingen.lean` (3:296 lid 1, veroordeling tot nakoming) en `Boek6/OnrechtmatigeDaad.lean` (6:162) voor de [zaak over consulaire bijstand in Gaza](../../../Rechtspraak/RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md). Boek 6: BWBR0005289, toestand 1-1-2024.

## Interpretatiekeuzes

- "in de gemeente Nissewaard gevestigd" (5:13 lid 3 c) is gelezen als statutaire zetel (2:27 lid 4 a, 2:286 lid 4 d), niet als feitelijk adres.
