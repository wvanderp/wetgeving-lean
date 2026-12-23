# Burgerlijk Wetboek

Toelichting bij APV 1:1, ‘openbaar water’ en ‘rechthebbende’.

[Brondocument](https://wetten.overheid.nl/BWBR0005288/2024-02-09)

Bronnen (BWB-repository, geldend op 9 februari 2024): Boek 1 BWBR0002656 (toestand 1-1-2024; voor "ontzetting" ook 1-11-2014), Boek 2 BWBR0003045 (1-1-2024), Boek 3 BWBR0005291 (25-6-2023), Boek 5 BWBR0005288 (1-1-2024), Boek 7 BWBR0005290 (1-1-2024), Boek 7A BWBR0006000 (1-1-2019).

- [x] APV 1:1 "rechthebbende" → `Boek5/Rechten.lean`: `Recht`, `Recht.soort` (zakelijk of persoonlijk), `Recht.geeftGebruik` en het koppelpunt `rechtsgrondVanZeggenschap : Recht → Object → Option Rechtssoort` (gekoppeld in `Apv.H1.Zeggenschap.rechtsgrond` en `Apv.H1.art1_1_rechthebbende`). "Openbaar water" definieert de APV zelf; Boek 5 is daarvoor niet nodig.
- [x] Zaak, onroerend en roerend (3:2, 3:2a, 3:3) in `Boek3/Zaken.lean`: `art3_2_zaak`, `art3_3_onroerend`, `art3_3_lid2_roerend`.
- [ ] Bevinding: het BW definieert "zakelijk recht" en "persoonlijk recht" niet. De indeling in `Recht.soort` is een interpretatie; alleen erfpacht (5:85) en opstal (5:101) noemt de wet zelf zakelijk recht.
- [ ] Bevinding: pand- en hypotheekhouder en de gerechtigde tot een erfdienstbaarheid zijn wel zakelijk gerechtigd, maar hebben geen zeggenschap over de zaak en zijn dus geen rechthebbende (`hypotheekhouder_geenZeggenschap`).

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] `Boek1/CurateleEnGezag.lean`: `staatOnderCuratele` voor 3:7 lid 1 a, `ontzet_letterlijk` en `ontzet_ruim` voor 3:7 lid 1 b. `art3_3_onroerend` en `rechtsgrondVanZeggenschap` voor 3:6 lid 2 j en 3:22 lid 1. APV 3:7 lid 1 a–b → Boek 1, art. 1:378 e.v., 1:266 e.v. en 1:327 e.v. (curatele, ouderlijk gezag en voogdij; verifieer de historische term ‘ontzet’). 3:6 lid 2 j en 3:22 lid 1 via APV 1:1 → gebruiksrecht, zakelijke/persoonlijke rechten en art. 3:3 (onroerende zaak).  Gekoppeld in `Apv.H3.art3_7_lid1_geldt`, `art3_6_lid2_voldoet` en `rechthebbendeOpOnroerendeZaak`.
- [ ] Bevinding: "ontzet uit het ouderlijk gezag of de voogdij" bestaat niet meer. In de toestand van 1 november 2014 kenden 1:269 en 1:327 ontzetting; het geldende recht kent alleen beëindiging (1:266, 1:327). Letterlijk gelezen is APV 3:7 lid 1 b leeg voor maatregelen naar geldend recht (`ontzet_letterlijk_leegNaarGeldendRecht`). De gronden verschillen ook: slecht levensgedrag en een veroordeling zijn geen grond meer.
- [x] APV 3:17 lid 2 c → 2:10 lid 3 en 3:15i (zeven jaren) in `Boek2/Administratie.lean`: `art2_10_bewaarjaren`, `art2_10_bewaringNageleefd`. Beide gelden met dezelfde termijn. De fiscale bewaarplicht staat in de Algemene wet inzake rijksbelastingen (andere regeling). Wanneer de zeven jaren beginnen, zegt de tekst niet. Gekoppeld in `Apv.H3.art3_17_Stuk.bewaringNageleefd`.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] `grondeigenaarOfGebruiksgerechtigde` (4:9a), `art3_3_onroerend` (4:15) en `rechtsgrondVanZeggenschap` (4:18 lid 2) in `Boek5/Rechten.lean` en `Boek3/Zaken.lean`. Art. 5:42 staat alleen in de toelichting en is overgeslagen. APV 4:9a (‘grondeigenaar’, ‘recht op gebruik’), 4:15 (‘onroerende zaak’) en 4:18 lid 2 (‘rechthebbende’ via APV 1:1) → art. 3:3, Boek 5 en de toepasselijke persoonlijke gebruiksrechten, waaronder huur en pacht. Toelichting 4:11 → art. 5:42 (bomen bij de erfgrens) en [ABRvS 16 augustus 2017](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RVS:2017:2197).

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] `statutairAlgemeenBelangIn` in `Boek2/Rechtspersonen.lean` (5:13 lid 3 c), met `art2_26_vereniging`, `art2_285_stichting`; `rechtsgrondVanZeggenschap` (5:19, 5:25); `zakelijkGerechtigdeHuurderOfPachter` (5:33 lid 3 d), met `art7_201_huur`, `art7_311_pacht` en `art7A_1777_bruikleen` in `Boek7/HuurEnPacht.lean`. 5:13 lid 3 c → Boek 2 art. 26–27 en 285–286 (vereniging, stichting en statuten). 5:19 en 5:25 leden 4–5 → APV 1:1 en de zakelijke of persoonlijke titel achter de zeggenschap. 5:33 lid 3 d–e → toepasselijke zakelijke rechten en Boek 7 art. 201 en 311 (huur en pacht).
- [ ] Interpretatie: "in de gemeente Nissewaard gevestigd" (5:13 lid 3 c) is gelezen als statutaire zetel (2:27 lid 4 a, 2:286 lid 4 d), niet als feitelijk adres.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:28a lid 2 g → `Art2_28a_Aanvraag.g`; 2:28d c → `art2_28d_voldoet`.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:37b lid 4 b → `Art2_37b_EigenWoning.volledigEigenaar`.
- [ ] Bevinding: 5:33 lid 3 d noemt huurders, pachters en zakelijk gerechtigden, geen bruikleners. Een bruiklener is wel rechthebbende (APV 1:1) maar niet vrijgesteld (`bruikleen_en_erfdienstbaarheid_verschillen`).
