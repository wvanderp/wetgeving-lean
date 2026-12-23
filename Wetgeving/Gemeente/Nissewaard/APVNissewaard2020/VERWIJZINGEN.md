# Verwijzingen naar andere regelingen

Per regeling: welke APV-artikelen haar gebruiken, met welke declaratie, en welke keuze daarbij is gemaakt.

## Verordening (EU) 2016/679, Algemene verordening gegevensbescherming

- APV 3:17 lid 2 c → art. 5 lid 1 e, 6 en 9 in `H02/Bewaren.lean` (`bewaringNageleefd`), als bovengrens naast de bewaartermijn van art. 2:10 [BW](../../../Rijk/BurgerlijkWetboek/README.md). Gekoppeld in `APVNissewaard2020.H3.art3_17_Stuk.bewaringNageleefd`.

## Activiteitenbesluit milieubeheer

- Koppelpunten: `art1_2_type` in `APVNissewaard2020.H4.art4_1_afd1VanToepassing` (4:1); `art1_1_gevoeligGebouw` en `art1_1_gevoeligTerrein` in `APVNissewaard2020.H4.art4_5_lid1_meetpunt` (4:5) en `art4_2_lid6_meetpunt` (4:2); `reclame_voorziet` in `APVNissewaard2020.H4.art4_15_overtreding` (4:15).
- Koppelpunt `geldendeNorm (s : Geluidsituatie)`: de grenswaarde achter `APVNissewaard2020.H4.Regime.activiteitenbesluit`.
- Koppelpunt `art3_148_overtreding` voor APV 4:2 lid 2 en 4:3 lid 2.
- APV 4:1 → art. 1.1 en afdeling 2.8 (type A/B/C, gevoelige gebouwen en terreinen). 4:2 leden 1–2 en 4:3 leden 1–2 → art. 2.17, 2.17a, 2.19, 2.19a, 2.20, 2.21 en 3.148. 4:5 lid 1 → art. 2.18 lid 1 f en lid 5 (onversterkte muziek). 4:15 lid 2 → toepasselijke bepaling over reclame, licht of hinder. Gebruik de tekst van 31 december 2023. De toelichting bij 4:2 en 4:3 gebruikt ook het vroegere nummer 4.113; vergelijk met art. 3.148 en volg het omgevingsrechtelijke overgangsrecht.

## Alcoholwet (voorheen Drank- en Horecawet)

- 2:34a: `art1_alcoholhoudend`, `art1_horecabedrijf`, `art1_horecalokaliteit`, `art1_inrichting`, `art1_paracommercieel`, `art1_sterkeDrank`, `art1_slijtersbedrijf`, `art1_zwakAlcoholhoudend` vervangen de parameter `alcoholwet` van `APVNissewaard2020.H2.art2_34a_betekenis`. 2:34b: `paracommercieelSportief`; `art4_lid3_apv2_34b` toetst dat de verordening de verplichte onderwerpen regelt; `art4_lid4_kanOntheffen` is een ontheffing die de APV niet noemt. 2:34c en 2:38a lid 1 c: `art3_vergunningplichtig` en `art3_lid1_overtreding`. 2:48 lid 2: `terrasBijHorecabedrijf` (a) en `art35_geldt` (b), voor `horecaTerras` en `anderePlaatsMetOntheffing35`. APV 2:34a–2:34c → art. 1, 3 en 4 (acht begrippen, vergunning en paracommercie). 2:38a lid 1 c → vergunningplicht art. 3. 2:48 lid 2 → art. 1 en 35, in de APV met de oude naam Drank- en Horecawet. Toelichting afdeling 4 → ook art. 8 en eisen aan leidinggevenden.
- Voor APV 3:7 lid 1 i is alleen nodig dat een uitspraak een overtreding van deze wet betreft; dat is een feit uit het vonnis. Het verbod van art. 3 staat in `art3_lid1_overtreding`. APV 3:7 lid 1 i → de overtreden bepalingen bij of krachtens de Alcoholwet per uitspraak of strafbeschikking. Toelichting 3:2 → historisch art. 1 lid 1, definitie ‘leidinggevende’ onder 1°, in de Drank- en Horecawet van vóór 1 juli 2021.
- Gekoppeld in `APVNissewaard2020/H2`: 2:34a → `art2_34a_betekenis`; 2:34b → `art2_34b_soort`, `art2_34b_lid1_4_overtreding` en `Art2_34b_Ontheffing.geldtOp`; 2:34c → `art2_34c_kanBeperken`.

## Algemene termijnenwet

- APV 1:2 via art. 145 Gemeentewet.
- Koppelen (fase 2): APV 1:2 is gekoppeld (`APVNissewaard2020.H1.art1_2_uitersteBeslisdatum` gebruikt `verschuif`); APV 4:2–4:3 ook (`APVNissewaard2020.H4.art4_3_lid2_tijdig` en `art4_3_lid6_omwonendenTijdig` gebruiken `werkdagenTussen`); APV 2:9, 5:13 lid 3 c en 5:24 lid 2 → `isFeestdag`/`vorigeWerkdag` in plaats van de parameter `Feestdagen` in `APVNissewaard2020/H2/Lokaal.lean`.
- Gekoppeld in `APVNissewaard2020/H2`: 2:28g en 2:28i → `binnenTermijn` (`H2/Termijnen.lean`), via art. 145 Gemeentewet.
- Gekoppeld in `APVNissewaard2020/H2`: 2:36 → `art2_36_nageleefd`; 2:37d → `art2_37d_nageleefd`; 2:34b lid 7 → `art2_34b_lid7_tijdig`.
- APV 3:3 lid 3 en 3:11 lid 2 → art. 1–3 via art. 145 Gemeentewet. De terugrekenende aanvraaggrens valt onder art. 1 lid 2. Gekoppeld in `APVNissewaard2020.H3.art3_3_lid3_uitersteBeslisdatum`.
- Gebruik art. 3 in de APV-kalender voor 4:3 leden 2 en 6, met het [gelijkstellingsbesluit van 8 maart 2022](https://zoek.officielebekendmakingen.nl/stcrt-2022-7812.html).
- 5:13 lid 3 c en 5:24 lid 2 → art. 1–4, via Gemeentewet art. 145; terugrekenende meldingstermijnen worden niet verlengd (art. 1 lid 2). 5:8 lid 3 b → vergelijk art. 3 voor de feestdagkwalificatie, inclusief het afzonderlijke gelijkstellingsbesluit en de vraag of dat buiten termijnberekening doorwerkt.

## Algemene wet bestuursrecht

- Gedeelde aanvraagbegrippen en de toelichting bij APV 1:2, 1:3 en 1:6.
- APV 1:2 en 3:3 lid 3 gebruiken de opschortingsberekening. Alleen dagen na ontvangst waarop de termijn loopt tellen mee. De aanvraag in APV 1:2 om een omgevingsvergunning blijft buiten het bereik van die APV-termijn.
- De toepasselijkheidskeuzes uit hoofdstuk 2 kunnen worden doorgegeven aan `art1_2_beschikkingVanRechtswege` of rechtstreeks aan `Awb.art4_20b_beschikking`. APV 2:64 lid 6 heeft een eigen functie die de termijn en de verlening combineert. Hoofdstuk 5 gebruikt `APVNissewaard2020.H1.LexSilentio`. Voor APV 3:3 lid 4 is bewezen dat geen fictieve beschikking ontstaat.
- Het dossier levert de toepasselijke opschortingsgronden, eventuele kalendercorrectie, rechtsgeldige bekendmaking en open normen zoals noodzakelijkheid. De berekening van art. 4:20d geeft de eerste mogelijke dwangsomdag en het tarief voor een vastgesteld aantal dagen. Art. 4:8, 4:19 en 6:2 zijn niet uitgewerkt: geen APV-norm gebruikt ze.
- Gekoppeld via APV 6:2: 3:2 en 3:20 (`APVNissewaard2020.H3.art3_2_bezoeker`, `APVNissewaard2020.H3.art3_20_magVerwijderingsbevelGeven`).
- Gekoppeld: APV 2:79 (`APVNissewaard2020.H2.art2_79_kanLastOpleggen`, vormen van de last).
- Gekoppeld: APV 6:2 met `art5_11_toezichthouder` (`APVNissewaard2020.H6.art6_2_awb5_11`).
- APV 2:10 lid 8, 2:25 lid 9, 2:28 lid 4, 2:29 lid 10, 2:37b lid 5, 2:38a lid 14, 2:39 lid 4, 2:64 lid 6, 2:67 lid 3, 2:72 lid 2, 2:73a lid 4 en 2:78 lid 6 → § 4.1.3.3, art. 4:20a–4:20f. 2:79 leden 2–3 → titel 5.3 (bestuursdwang en dwangsom).
- APV 3:3 lid 4 → § 4.1.3.3, art. 4:20a–4:20f. Volg voor 3:3 lid 3 en 3:11 art. 4:5 en 4:13–4:15 (aanvraag, aanvang en opschorting), en voor 3:2 en 3:20 art. 5:11 (toezichthouder).
- 5:2 lid 5, 5:3 lid 3 en 5:13 lid 5 sluiten § 4.1.3.3, art. 4:20a–4:20f, uit; 5:6 lid 4, 5:7 lid 3, 5:8 lid 5 en 5:36 lid 4 verklaren die van toepassing. Volg art. 4:5 en 4:13–4:15 voor aanvraag en termijn, en art. 1:3 en 3:40 e.v. voor besluiten. 5:13 lid 4 g → onderzoek kostenverhaal, in het bijzonder art. 5:25 wanneer sprake is van bestuursdwang. 5:18 lid 2 → art. 4:4–4:5; toelichting 5:34 → art. 4:5 en samenloop met de Wm.
- 6:2–6:3 → art. 1:3, 3:40 e.v. en 5:11–5:20 (aanwijzingsbesluit, toezicht, legitimatie, reikwijdte en grens bij woningen); art. 5:27 bij bestuursdwang. 6:5 lid 1 en toelichting → art. 1:3 en titel 4.1 (kwalificatie, status besluit, overgang aanvraag of bezwaar per dossier). Toelichting handhaving → art. 1:6 en hoofdstuk 5 (onderscheid bestuurlijke sanctie en strafrecht).

## Algemene wet inzake rijksbelastingen

- Koppelpunt `FiscaleStrafbeschikking.onherroepelijkOp`, via [Sv](../../../Rijk/WetboekVanStrafvordering/README.md).
- Gekoppeld: APV 3:7 lid 2 b (`APVNissewaard2020.H3.Transactiegrond.bestaat` gebruikt `art76_onderdelenOp`) en 3:17 lid 2 c (`APVNissewaard2020.H3.art3_17_Stuk.bewaringNageleefd` gebruikt `art52_lid4_nageleefd`).
- APV 3:7 lid 2 b → de tekst noemt art. 76 lid 3 a. Vergelijk de historische transactiegrondslag met art. 76 leden 1–3 op de peildatum (fiscale strafbeschikking); volg de wijziging via Wet OM-afdoening. 3:17 lid 2 c → art. 52 als mogelijke bewaarplicht voor fiscale administratie, per gegevenssoort vast te stellen.

## Algemene wet op het binnentreden

- Koppelpunt: `rechtmatigZonderToestemming : Binnentreding → Bool` combineert legitimatie (art. 1), machtiging (art. 2–6) en de nachtelijke uren en afwezigheid (art. 7). `Binnentreding.bevoegdheid` is de plek voor de uitkomst van APV 6:3 en `Gemeentewet.art149a`.
- `art2_zonderMachtigingOnrechtmatig`: een bevoegdheid uit APV 6:3 alleen is niet genoeg.
- Gekoppeld: `APVNissewaard2020.H6.art6_3_rechtmatig` vult `Binnentreding.bevoegdheid` met APV 6:3.
- 6:3 → art. 1–4 en 6–11 voor toepasselijke voorwaarden en verslaglegging, samen met Grondwet art. 12 en Gemeentewet art. 149a. Bepaal de beoordeling per bevoegdheid en zaak.

## Arbeidsomstandighedenwet

- APV 3:15 lid 2 j → art. 1 en 15 in `H03/Bedrijfshulpverlening.lean` (`beheerderGeschiktVoorBhv`, `art15_voldoet`). Bron: toestand 20 juni 2023, geldend op 9 februari 2024. Gekoppeld in `APVNissewaard2020.H3.art3_15_lid2_j`.

## Bekendmakingswet

- Koppelpunt: `verordening_inwerkingtreding plaatsing aangewezen` geeft de eerste dag waarop een gemeentelijke verordening geldt, of `none` zonder plaatsing in het gemeenteblad. `verordening_dagNaBekendmaking` past dit toe op de formulering van APV 6:6. `art4_5_6_voorgeschrevenBlad` geeft het blad voor elk ander besluit (de [Awb](../../../Rijk/AlgemeneWetBestuursrecht/README.md), art. 3:42, gebruikt dit).
- Gekoppeld: APV 6:6 in `APVNissewaard2020/H6/Slotbepalingen.lean` (`art6_6_inwerkingtreding` neemt een `Plaatsing`).
- 6:6 → art. 2, 6 en 8 (gemeenteblad, bekendmaking en inwerkingtreding). Gebruik voor de oorspronkelijke bekendmaking op 28 april 2020 ook de toen geldende Gemeentewet. Verifieer wijzigingen via de afzonderlijke bekendmaking.

## Besluit activiteiten leefomgeving

- Koppelpunten `art2_11_voorziet` en `afd3_9_voorziet`.
- APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4 → "regels gesteld bij of krachtens de Omgevingswet": `art8_1_regelsGesteld` (weg) of `art6_1_regelsGesteld` (waterstaatswerk; niet bij 2:64). Zij gelden alleen voor wegen en wateren van het Rijk.
- APV 4:6 lid 3, 4:6a lid 2, 4:6b lid 2 → `art2_11_voorziet mba .geluidhinder`; 4:13 lid 3 → `art2_11_voorziet mba .afvalbeheer`. Interpretatie: is een activiteit aangewezen in hoofdstuk 3, dan voorziet de specifieke zorgplicht van art. 2.11 in de hinder. Huisdieren en kleine aantallen landbouwhuisdieren vallen er niet onder (`art3_200_huisdier_niet`).
- APV 4:11 → afdeling 11.3 geldt *naast* de gemeentelijke vergunning; geen koppeling in de norm, wel `art11_126_meldplicht`. Voor losse bomen (minder dan 10 are) geldt alleen de APV (`art11_111_kleine_oppervlakte`).
- 5:32 lid 3 → `afd3_9_voorziet`; gekoppeld in `APVNissewaard2020.H5.art5_32_lid3_afdeling3_9`, alleen voor motorsport. In de ruime lezing van "de Omgevingswet" is de afzonderlijke vermelding overbodig (`afd3_9_voorziet_dan_bal`). Alleen een *geëxploiteerd* terrein telt (`art3_304_incidenteel_niet`).
- 5:20 lid 1, 5:24 lid 4, 5:25 lid 3 en 5:30 lid 2 → `art6_1_regelsGesteld` en (5:20) `art8_1_regelsGesteld`. Bevinding: op rijkswateren valt elke activiteit onder art. 6.6 en 6.57 onder c, ook zwemmen en afmeren (`art6_1_zwemmen`); deze APV-artikelen gelden daar dus niet. Gekoppeld in `APVNissewaard2020.H5` (`Water.lean`).
- 5:34 verwijst niet naar het Bal. Voor de samenloop is art. 3.40d uitgewerkt (`art3_40d_aangewezen`): bedrijfsafval in de openlucht verbranden is een aangewezen activiteit, nog niet ingezameld huishoudelijk afval niet.

## Besluit ex artikel 4, vierde lid, en artikel 5, tweede lid, der Zondagswet

- APV 5:32 lid 3 → via art. 4 lid 4 Zondagswet: `Zondagswet.art4_lid4_openbareVermakelijkheid`, gekoppeld in `APVNissewaard2020.H5.art5_32_lid3_zondagswet`.

## Besluit bouwwerken leefomgeving

- APV 1:1, ‘gebouw’.
- ‘gebouw’ → `bijlageI_gebouw`, gebouwd op `Omgevingswet.art1_1_gebouw`; `bijlageI_gebouw_is_bouwwerk` bewijst dat een gebouw altijd een bouwwerk is. Gekoppeld in `APVNissewaard2020.H1.art1_1_gebouw` en `APVNissewaard2020.H1.art1_1_gebouw_is_bouwwerk`.
- `bijlageI_gebouw`. APV 4:9 gebruikt ‘gebouwen’ uit APV 1:1 → bijlage I, ‘gebouw’. Volg de daarin gebruikte begrippen en bepaal bij concrete riolen of putten de ligging ten opzichte van het gebouw.
- `bijlageI_gebouw`, `vaartuig_voorziet`, `art2_31_hoofdstukGeldt`, `art2_31_uitgezonderdWoonschip`, `art3_5_zorgplicht`. 5:9 en 5:22 → bijlage I, gebouw via 1:1. 5:25 lid 3 → selecteer bouwregels voor het betrokken woonschip of andere bouwwerken; volg ook bijlage Omgevingswet (bouwwerk, uitzonderingen voor varende schepen). Vergelijk de historische toelichting over het Bouwbesluit 2012. Gekoppeld in `APVNissewaard2020.H5` (`Water.lean`).

## Besluit buitengewoon opsporingsambtenaar

- Gekoppeld: APV 6:2 en 6:3 in `APVNissewaard2020/H6/Slotbepalingen.lean` (`Persoon.boa`, `Persoon.belastMetOpsporing`, `art6_3_bevoegd`).
- 6:2 lid 1 en 6:3 via art. 142 Sv → art. 2–4 en overige toepasselijke voorwaarden over akte, bevoegdheidsgebied, beëdiging en taak. Volg de aanwijzing en toepasselijke uitvoeringsregeling, met onderscheid tussen opsporing en APV-toezicht.

## Besluit geluidhinder

- Koppelpunt APV 4:5 lid 1 c: `art1_1_lid1d_verblijfsruimte (g : Gebouw) (r : Ruimtesoort)` is gebruikt in `APVNissewaard2020.H4.art4_5_lid1c_ruimte`.
- APV 4:5 lid 1 c → art. 1.1 lid 1 d (verblijfsruimte en categorieën). Volg de definities waarnaar dit onderdeel verwijst.

## Besluit geluidproduktie sportmotoren

- 5:32 lid 3 → **koppelpunt:** `art2_voorziet`, gekoppeld in `APVNissewaard2020.H5.art5_32_lid3_sportmotoren`. Interpretatiekeuze: het besluit voorziet in elk gebruik van een sportmotor, ook als het toegestaan is; niet in het enkel aanwezig hebben.

## Besluit omgevingsrecht

- Koppelpunt: `art2_1_aangewezen (k : Kenmerken)`, met `bijlageI_C_categorieen` voor de lijst van categorieën. [Wet milieubeheer](../../../Rijk/WetMilieubeheer/README.md) art. 1.1 lid 3 en 4 gebruikt het voor "inrichting" (APV 2:60, 4:1, 4:6, 4:6a, 4:13, 5:34).
- Niet uitgewerkt, wel als grond in te vullen (`NietUitgewerkt`): 1.4 b en d, 2.7 a–c, g–l, n, o en q–s, 4.4, 5.4, 6.3, 7.5 a–c en e–j, 8.3 a–h, k en m–p, 9.4, 11.4, 12.3, 12.4, 13.4, 14.3, 15.2, 16.4, 25.2, 27.4, 28.10 en 29.3. Zij betreffen industrie, chemie, grote veehouderij, vervoer, afval en defensie, en verwijzen naar andere besluiten en EU-verordeningen. Zij komen bij festiviteiten (APV 4:2–4:5) niet voor. De gronden van onderdeel B (`OnderdeelB`) en de IPPC-installatie zijn feiten, omdat zij afhangen van de reikwijdte van andere besluiten.
- Bijlage II art. 4 en art. 2.2aa staan alleen in de toelichting op de APV en zijn voor geen definitie nodig. Zij zijn daarom overgeslagen (hieronder open).

## Besluit uitvoering Wet arbeid vreemdelingen 2022

- Uitvoering van art. 3 en 4 van de [Wet arbeid vreemdelingen](../../../Rijk/WetArbeidVreemdelingen/README.md). De APV noemt het besluit niet, maar 2:28b lid 2 c verwijst naar het "bij of krachtens" die wet bepaalde.

## Besluit vaststelling zomertijd

- APV 2:29 lid 8 ("de officiële tijd") → `art2_overgang`, `art1_minuten`, `art2_kloktijd`.

## Besluit vervoer gevaarlijke stoffen

- Hoort bij de [Wet vervoer gevaarlijke stoffen](../../../Rijk/WetVervoerGevaarlijkeStoffen/README.md) (APV 2:73b lid 3). Een toegestane handeling blijft onder de wet vallen: art. 4 lid 4 stelt er eigen eisen aan. `art4_carbidschieten` wordt gebruikt in `APVNissewaard2020.H2.art2_73b_inAuto`.

## Besluit voertuigen

- 5:4 (alleen via de toelichting) → art. 4–12 met art. 72 en 73 Wvw 1994 (`H03/Keuringsplicht.lean`): keuringsplicht (`art4_keuringsplicht`) en op de weg staan (`art11_magOpDeWegStaan`).

## Binnenvaartpolitiereglement

- **Koppelpunten** met toepassingsgebied ([Vaststellingsbesluit](../../../Rijk/VaststellingsbesluitBinnenvaartpolitiereglement/README.md)) in [Samenloop](Samenloop/Binnenvaartpolitiereglement.lean): 5:24 → `art7_01_voorzietVoorwerp`; 5:25 → `art7_02_voorzietLigplaats`; 5:28 → `art1_13_voorzietBeschadiging`; 5:30 → `art8_08_voorziet`. Gekoppeld in `APVNissewaard2020.H5`: `art5_24_lid4_voorzien`, `art5_25_lid3_voorzien`, `art5_28_lid2_voorzien` en `art5_30_lid2_voorzien` (`art5_30_wijkt_voor_bpr8_08`).
- Interpretatiekeuze 5:28: art. 1.13 verbiedt een schip een verkeersteken te beschadigen en voorziet dus; art. 1.14 legt bij een kunstwerk alleen een meldplicht op, die volgens de toelichting "bovendien nog" naast APV 5:28 geldt (`art1_14_brug`).
- Interpretatiekeuze 5:25: het BPR voorziet als het de ligplaats verbiedt of met een teken E.5–E.7 toestaat. Bevinding: op de Oude Maas en het Spui verbiedt art. 9.03 elke ligplaats al (`art7_02_spui`), zodat een aanwijzing op grond van APV 5:25 daar niets toevoegt.

## Bouwbesluit 2012

- `art1_1_logiesverblijf`, `art1_1_logiesgebouw`, `art1_1_valtOnderLogies` (H01/Logies). APV 2:37a a en toelichting bij 2:79 → art. 1.1 en logiesfunctie, logiesgebouw en logiesverblijf. Historische tekst van 31 december 2023. Onderzoek de verwijzing na intrekking en het onderscheid met het Besluit bouwwerken leefomgeving.
- Gekoppeld in `APVNissewaard2020/H2`: 2:37a a → `art2_37a_kamerverhuurbedrijf`.
- `art7_6_lid2_lid3_toegestaan` (H07/BrandgevaarlijkeStoffen): art. 7.6 lid 2 en lid 3 onder a–d met tabel 7.6. APV 4:1 → art. 1.2 Activiteitenbesluit, type A onder i, 11°.

## Burgerlijk Wetboek

- APV 1:1 "rechthebbende" → `Boek5/Rechten.lean`: `Recht`, `Recht.soort` (zakelijk of persoonlijk), `Recht.geeftGebruik` en het koppelpunt `rechtsgrondVanZeggenschap : Recht → Object → Option Rechtssoort` (gekoppeld in `APVNissewaard2020.H1.Zeggenschap.rechtsgrond` en `APVNissewaard2020.H1.art1_1_rechthebbende`). "Openbaar water" definieert de APV zelf; Boek 5 is daarvoor niet nodig.
- APV 3:7 lid 1 a–b → Boek 1, art. 1:378 e.v., 1:266 e.v. en 1:327 e.v. (curatele, ouderlijk gezag en voogdij; verifieer de historische term ‘ontzet’). 3:6 lid 2 j en 3:22 lid 1 via APV 1:1 → gebruiksrecht, zakelijke/persoonlijke rechten en art. 3:3 (onroerende zaak).  Gekoppeld in `APVNissewaard2020.H3.art3_7_lid1_geldt`, `art3_6_lid2_voldoet` en `rechthebbendeOpOnroerendeZaak`.
- APV 3:17 lid 2 c → 2:10 lid 3 en 3:15i (zeven jaren) in `Boek2/Administratie.lean`: `art2_10_bewaarjaren`, `art2_10_bewaringNageleefd`. Beide gelden met dezelfde termijn. De fiscale bewaarplicht staat in de Algemene wet inzake rijksbelastingen (andere regeling). Wanneer de zeven jaren beginnen, zegt de tekst niet. Gekoppeld in `APVNissewaard2020.H3.art3_17_Stuk.bewaringNageleefd`.
- `grondeigenaarOfGebruiksgerechtigde` (4:9a), `art3_3_onroerend` (4:15) en `rechtsgrondVanZeggenschap` (4:18 lid 2) in `Boek5/Rechten.lean` en `Boek3/Zaken.lean`. Art. 5:42 staat alleen in de toelichting en is overgeslagen. APV 4:9a (‘grondeigenaar’, ‘recht op gebruik’), 4:15 (‘onroerende zaak’) en 4:18 lid 2 (‘rechthebbende’ via APV 1:1) → art. 3:3, Boek 5 en de toepasselijke persoonlijke gebruiksrechten, waaronder huur en pacht. Toelichting 4:11 → art. 5:42 (bomen bij de erfgrens) en [ABRvS 16 augustus 2017](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RVS:2017:2197).
- `statutairAlgemeenBelangIn` in `Boek2/Rechtspersonen.lean` (5:13 lid 3 c), met `art2_26_vereniging`, `art2_285_stichting`; `rechtsgrondVanZeggenschap` (5:19, 5:25); `zakelijkGerechtigdeHuurderOfPachter` (5:33 lid 3 d), met `art7_201_huur`, `art7_311_pacht` en `art7A_1777_bruikleen` in `Boek7/HuurEnPacht.lean`. 5:13 lid 3 c → Boek 2 art. 26–27 en 285–286 (vereniging, stichting en statuten). 5:19 en 5:25 leden 4–5 → APV 1:1 en de zakelijke of persoonlijke titel achter de zeggenschap. 5:33 lid 3 d–e → toepasselijke zakelijke rechten en Boek 7 art. 201 en 311 (huur en pacht).
- Gekoppeld in `APVNissewaard2020/H2`: 2:28a lid 2 g → `Art2_28a_Aanvraag.g`; 2:28d c → `art2_28d_voldoet`.
- Gekoppeld in `APVNissewaard2020/H2`: 2:37b lid 4 b → `Art2_37b_EigenWoning.volledigEigenaar`.

## Landelijk collecterooster CBF

- Koppelpunten APV 5:13 lid 3: `toegewezen` (onder b) en `collectevrij` (onder c), gekoppeld in `APVNissewaard2020.H5` (`Collecteren.lean`). Zij sluiten elkaar uit (`collectevrij_nietToegewezen`).
- Niet gevonden: een collecterooster of roosterbesluit van Nissewaard zelf. De APV verwijst rechtstreeks naar het landelijke rooster.

## Dienstenrichtlijn (2006/123/EG)

- 5:18 lid 4 b → `beperkingNoodzakelijk`. Bevinding: de APV noemt alleen noodzaak wegens een dwingende reden; is de standplaats een dienst, dan eist art. 15 lid 3 ook evenredigheid en geen discriminatie (`lichterMiddel_geenBeperking`). Gekoppeld in `APVNissewaard2020.H5.art5_18_lid4b_grond`.

## Dienstenwet

- 5:15, 5:18 en 5:23 → `art28_fictieVanToepassing` met `art2_dienstenvergunning`. Bevinding: deze artikelen zwijgen over paragraaf 4.1.3.3 Awb. Is de activiteit een dienst, dan ontstaat bij te laat beslissen een vergunning van rechtswege (`zwijgendArtikel_hangtAfVanDienst`). Gekoppeld in `APVNissewaard2020.H5.fictieBijZwijgen`.

## Besluit gelijkstelling feestdagen van 8 maart 2022

- APV 4:3 leden 2 en 6 → de in het besluit opgenomen dagen uit 2023–2025 via art. 3 lid 3 Algemene termijnenwet, waaronder 10 mei en 27 december 2024. Volg latere besluiten voor een andere peildatum.
- 5:8 lid 3 b → de gelijkstelling geldt "voor de toepassing van deze wet" (art. 3 lid 3 Algemene termijnenwet). Het parkeervenster is geen termijn; gebruik daar `isFeestdag`, zonder deze dagen.

## Gemeentewet

- APV 1:1 (‘college’) en 1:2 (termijnberekening).
- APV 1:1 ‘college’.
- APV 1:2 gebruikt art. 145 in `APVNissewaard2020.H1.art1_2_atw`.
- Gekoppeld: APV 6:1 → art. 154 (`APVNissewaard2020.H6.art6_1_binnen_art154`), 6:3 → art. 149a (`APVNissewaard2020.H6.art6_3_binnen_art149a`), 2:75 → art. 154a (`APVNissewaard2020.H2.art2_75_kanOphouden`), 2:76 → art. 151b (`APVNissewaard2020.H2.art2_76_volgt_151b`), 2:77 → art. 151c (`APVNissewaard2020.H2.art2_77_kanPlaatsen`), 2:79 → art. 151d (`APVNissewaard2020.H2.art2_79_kanLastOpleggen`).
- Koppelpunt voor APV 6:6: `art142_2020_inwerkingtreding`. De uitkomst is gelijk aan die van de [Bekendmakingswet](../../../Rijk/Bekendmakingswet/README.md) (`art142_2020_gelijkAanBekendmakingswet`). Gekoppeld in `APVNissewaard2020/H6/Slotbepalingen.lean` (`APVNissewaard2020.H6.art6_6_inwerkingtreding`).
- APV 2:10 lid 7 en 3:2 volgen die verdeling buiten openbare samenkomsten en vermakelijkheden (`art2_10_lid7_volgt_art160`, `art3_2_volgt_art160`).
- Hoofdstuk XI (`H11/Burgemeester.lean`): art. 172 (openbare orde), 174 (toezicht op samenkomsten, vermakelijkheden en publieke gebouwen met erven) en 174a (sluiting van woningen en niet-publieke lokalen). Bron: BWB-toestand 2024-01-31_1, geldend op 9 februari 2024. APV 2:10 lid 7, 2:33 en 3:2 kwalificeren het gebouw of erf nu met `art174_lid1_publiekGebouwOfErf` en bewijzen dat zij art. 174 lid 3 volgen; APV 2:41 lid 1 gebruikt `Art174a_Besluit`.
- APV 2:10 lid 7 en 2:33 → art. 174; 2:41 lid 1 → art. 174a.
- APV 2:75 → art. 154a; 2:76 → art. 151b; 2:77 → art. 151c (plaatsen en bewaartermijn); 2:79 → art. 151d.
- APV 2:24 lid 1 c → art. 160 lid 1 g (`art160_lid1_g_marktbesluitOrgaan`): `APVNissewaard2020.H2.art2_24_lid1c_markt` gebruikt de markten van het college uit hoofdstuk 5.
- APV 3:2 ‘bevoegd bestuursorgaan’ → art. 174, leden 1 en 3 (voor publiek openstaand gebouw en bijbehorend erf).
- 5:14 lid 2 b, 5:17 lid 2 a en 5:22 lid 2 a noemen art. 160 lid 1 h; volg de materiële bevoegdheid in g (jaarmarkten en gewone marktdagen), vergelijk APV 2:24 lid 1 c en leg marktbesluiten per locatie vast. 5:13 lid 3 c en 5:24 lid 2 → art. 145. Toelichting water en 5:25 → art. 149 en 156 (verordenende bevoegdheid, delegatie). Gekoppeld in `APVNissewaard2020.H5.Collegemarkt`.
- 6:1 → art. 154 (`art6_1_binnen_art154`); 6:2–6:3 → art. 149a (`art6_3_binnen_art149a`); 125 en 154b zijn uitgewerkt.
- 6:5 lid 6 via APV 2:77 → art. 151c (cameratoezicht); 6:6 → art. 139 en 142 op 28 april 2020 (`H09/Bekendmaking2020.lean`). Art. 143 (mededeling aan het parket) raakt de inwerkingtreding niet.

## Grondwet

- Wom art. 1 lid 2 via APV 1:1. De toelichting bij handelsreclame noemt ook art. 7 leden 1 en 4.
- APV 1:1 ‘handelsreclame’ is gekoppeld via `Aanprijzing.alsUiting`.
- Werk de rechtspraak over het verspreidingsrecht (art. 7 lid 1, Tilburgse APV-arrest) verder uit dan de open norm "maakt het middel geheel onmogelijk", en bepaal welke APV-verboden (2:42, 5:15, 5:17) verspreidingsregels zijn.
- Toets of APV-begrip handelsreclame en het grondwettelijke begrip echt samenvallen (nu een interpretatiekeuze in APV 1:1).
- Nagelopen voor de APV-normen: 2:42 lid 7, 3:22 lid 2, 5:15 lid 3 b en 6:3 hebben een koppelpunt (`art7_lid1_drukpers` voor 5:15). De overige open punten zijn rechtspraak of verwijzingen uit de toelichting; daarvan hangt geen uitkomst van een norm af. Koppelen (fase 2): 5:15 lid 3 b.
- APV 2:42 lid 7 → art. 7: `art2_42_lid7_grondwet7` bewijst dat een inhoudsneutrale nadere regel niet onder het verlofverbod van art. 7 leden 2–3 valt.
- APV 3:22 lid 2 → art. 7 lid 1 (openbaren van gedachten en gevoelens): `art3_22_overtreding` gebruikt `art7_lid1_drukpers`.
- Via APV 1:1 en art. 1 lid 2 Wom gebruikt ‘openbare plaats’ in 3:18, 3:19 en 3:21 art. 6 lid 2.
- 4:8 via APV 1:1 en art. 1 lid 2 Wom → art. 6 lid 2.
- 5:14, 5:17 en 5:36 lid 1 a → art. 6 lid 2 via Wom en APV 1:1.
- 5:15 lid 3 b en toelichting 5:13–5:15 → art. 7 lid 1, verspreiden en colporteren. Toelichting 5:7 → art. 7 lid 4 (handelsreclame).
- 6:3 → art. 12 (huisrecht): grondslag (lid 1), legitimatie en mededeling van het doel (lid 2) en verslag (lid 3) staan in Lean. `art6_3_grondwet12_lid1`, `art6_3_grondwet12` en `art6_3_zonderLegitimatie` koppelen APV 6:3.

## Handelsregisterwet 2007

- Koppelpunt `nummerVanVestigingOp register nummer adres dag` voor 2:28a lid 2 f (`APVNissewaard2020.H2.Art2_28a_Aanvraag.f`) en 2:38a lid 6 b (`APVNissewaard2020.H2.art2_38a_lid6_volledig`).
- APV 2:28a lid 2 f en 2:38a lid 6 b → art. 5–6 en 9–12 (inschrijving, identificatie van onderneming en vestiging).
- Gekoppeld in `APVNissewaard2020/H2`: 2:28a lid 2 f → `Art2_28a_Aanvraag.f`.
- Koppelpunt `nummerVanOnderneming register nummer dag` (3:6 lid 2 b). Voor een beheerder (lid 3) die geen eigen onderneming heeft, bestaat zo'n nummer niet; 3:6 lid 3 vraagt het toch. APV 3:6 lid 2 b en lid 3 → art. 5–6 en 9–12 (inschrijving en identificatie); volg het Handelsregisterbesluit voor de registratiegegevens. Gekoppeld in `APVNissewaard2020.H3.art3_6_lid2_voldoet`.

## Hygiënerichtlijn voor seksbedrijven en sekswerkers

- Koppelpunt APV 3:15 lid 2 onder a: `hygiëneVolgensRichtlijn` gekoppeld in `APVNissewaard2020.H3.art3_15_lid2_a`.

## Invoeringsbesluit Omgevingswet

- APV 4:2–4:6 en 4:13 → via het tijdelijke omgevingsplan, art. 7.1 en bijlage II (bruidsschatregels voor geluid, festiviteiten, licht en zorgplicht). Vergelijk de op 9 februari 2024 doorwerkende regels met de historische verwijzingen in de APV.

## Invoeringswet Omgevingswet

- 5:18 leden 3 en 6 en 5:23 lid 3 → art. 4.6 en toepasselijke overgangsbepalingen, waaronder art. 4.103 e.v. voor voorbereidingsbesluiten. Volg oude planbesluiten en het tijdelijke omgevingsplan.

## Omgevingsbesluit

- Koppelpunt `art2_1a_isOmgevingsvergunning` op een `LokaleActiviteit` uit de [Wabo](../../../Rijk/WetAlgemeneBepalingenOmgevingsrecht/README.md), art. 2.2. APV 4:11 (kappen) en 2:12 (uitweg) zijn omgevingsvergunningen; 2:11 (weg aanleggen) alleen als ook een ruimtelijk plan een vergunning voor het werk eist (`art2_1a_apv`).
- Afdeling 4.1 (`H04/BevoegdGezag.lean`): aanwijzing van het gezag per activiteit (`art4_1_aanwijzing`) en het gezag voor een aanvraag (`art4_1_bevoegdGezag`). Dit is het "bevoegd gezag" van APV 1:1 en 4:11 (gekoppeld in `APVNissewaard2020.H1.art1_1_bevoegdGezag`).
- Niet uitgewerkt, want zonder betekenis voor de APV: de zware milieubelastende activiteiten, ontgrondingen vanaf 100.000 m³ en mijnbouw als magneetactiviteit, art. 4.4a en 4.14 (meervoudige aanvraag zonder gemeentelijke activiteit) en art. 4.16 (eens bevoegd gezag).

## Omgevingswet

- APV 1:1, 1:2 lid 3, 1:4 lid 3, 1:5 lid 2 en 1:6 lid 2.
- Formaliseer de begrippen bouwwerk, gebouw (`art1_1_gebouw`), beperkingengebied, beperkingengebiedactiviteit en omgevingsplanactiviteit uit [bijlage A](../../../Rijk/Omgevingswet/H01/Begrippen.lean). APV 1:1 kan de eerste kwalificaties afleiden uit constructie- en gebiedsgegevens.
- Bevoegd gezag bij één en bij meer activiteiten: art. 5.1–5.4 en 5.8–5.12 in [BevoegdGezag](../../../Rijk/Omgevingswet/H05/BevoegdGezag.lean), met de aanwijzingen uit het [Omgevingsbesluit](../../../Rijk/Omgevingsbesluit/README.md) (afdeling 4.1). Koppelpunt voor APV 1:1 "bevoegd gezag": `Wetgeving.Omgevingsbesluit.art4_1_bevoegdGezag`.
- Is een APV-vergunning een omgevingsvergunning (APV 1:2 lid 3, 1:4 lid 3, 1:5 lid 2, 1:6 lid 2, 2:10 lid 8)? Art. 22.8 met art. 2.1a Omgevingsbesluit: `Wetgeving.Omgevingsbesluit.art2_1a_isOmgevingsvergunning`. Kappen (4:11) en uitweg (2:12) wel, 2:11 alleen bij een planologische vergunningplicht, de rest niet.
- 2:21 lid 2 → `H10/Gedoogplichten.lean`, `art10_voorziet` op `Art10_2_Feiten` (gedoogplicht van rechtswege, art. 10.2) en een eventuele `Gedoogplichtbeschikking` (art. 10.11, 10.13–10.21a). Vervangt `owHfst10` in `APVNissewaard2020.H2.art2_21_gedoogplicht`.
- 2:28b lid 1 a, 2:37b lid 3 b, 2:38 lid 5, 2:38a lid 5 en 2:39 lid 3 b → `H02/Omgevingsplan.lean`, `art2_4_strijdMetOmgevingsplan` op een `Omgevingsplan`, een locatie en een activiteit. Vervangt de parameters `strijdOmgevingsplan`.
- 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4 → bijlage A (`art1_1_weg`, `art1_1_waterstaatswerk`, `Gebied`, `art1_1_beperkingengebiedactiviteitBij`). Voor de uitzondering zelf: `beperkingengebied_rijksregels`; 2:14 lid 3 → `apv2_14_voorziet`. Welke rijksregels gelden staat in het [Besluit activiteiten leefomgeving](../../../Rijk/BesluitActiviteitenLeefomgeving/README.md).
- APV 3:7 lid 1 k → `H16/VoorbereidingOmgevingsplan.lean`, `art16_30_strijdMetPlanOfOntwerp` (geldend plan of bekendgemaakte ontwerpwijziging). 3:9 lid 1 g → `art2_4_strijdMetOmgevingsplan`. Gekoppeld in `APVNissewaard2020.H3.art3_7_Situatie.strijdMetPlanOfOntwerp`.
- Alleen in de toelichting van de APV, dus niet uitgewerkt: volg het overgangsrecht voor het tijdelijke omgevingsplan en de oudere bestemmingsplannen in de toelichting 3:2, 3:4 en 3:10.
- 4:11 via 1:1 → `H05/BevoegdGezag.lean` en art. 22.8 (`art22_8_isOmgevingsvergunning`), ingevuld door het [Omgevingsbesluit](../../../Rijk/Omgevingsbesluit/README.md). De datumgrens staat in `H22/Overgangsrecht.lean` (`inwerkingtreding`, `laatsteDagOudRecht`).
- 4:18 → `OmgevingsplanNissewaard.kampeerterreinBestemd`. APV 4:1, 4:5 lid 1 c, 4:6a en 4:13 lid 1 → inwerkingtreding op 1 januari 2024 als grens voor de historische doelversies. 4:6 lid 3, 4:6a–b lid 2 en 4:13 lid 3 → bepaal welke regel bij of krachtens de wet het onderwerp en de situatie dekt. 4:11 via 1:1 → art. 5.1, 5.8 e.v. en 22.8 (vergunningplicht en bevoegd gezag bij voortgezette gemeentelijke regels). 4:18 lid 1 → art. 2.4 en hoofdstuk 22 (omgevingsplan en overgang).
- 5:18 en 5:23 → `OmgevingsplanNissewaard.strijdMetOmgevingsplan`. 5:5 lid 2 en 5:34 lid 1 → datum 1 januari 2024 als grens voor de historische Wm. 5:18 leden 3 en 6 en 5:23 lid 3 → art. 2.4, 4.14 e.v. en hoofdstuk 22. 5:20 lid 1, 5:24 lid 4 en 5:25 lid 3 → art. 1.1 en bijlage (beperkingengebiedactiviteit, weg en waterstaatswerk), art. 5.1 en de toepasselijke uitvoeringsregels. 5:25 lid 3, 5:30 lid 2 en 5:32 lid 3 → toepasselijke regel per activiteit en locatie.
- Aan de kant van de Omgevingswet: `Omgevingsbesluit.art2_1a_isOmgevingsvergunning` bepaalt welke APV-vergunning onder art. 5.1 lid 1 a valt; de strafbaarstelling zelf hoort bij de WED. 6:1 lid 3 via WED en APV 2:10–2:12 → art. 5.1 lid 1 a en 22.8 met de regels voor uit de verordening voortgezette vergunningplichten. Onderzoek per voorschrift de juridische koppeling van de WED aan de omgevingsvergunning.
- De algemene zorgplicht (art. 1.6 en 1.7) telt niet als "voorzien". Anders zou geen enkele APV-bepaling met deze uitzondering nog iets betekenen.
- **Interpretatiekeuze** `kapstokTelt` (= `true`, de letterlijke lezing), voor de hele APV op één plek vastgelegd in [Samenloop](Samenloop/Omgevingswet.lean). Op een erf of in een bouwwerk hangt het antwoord af van de lezing van art. 22.18 en 22.20 van het omgevingsplan (`overlast_in_tuin_hangt_af_van_lezing`). Met de gekozen lezing gelden APV 4:6 en 4:6a daar niet (`kapstokTelt_erf_en_bouwwerk`).

## Opiumwet

- Koppelpunt APV 2:30 lid 2: `art13b_voorziet (f : Art13b_Feiten)` vervangt `opium13bVoorziet` in `APVNissewaard2020.H2.art2_30_kanBesluiten` en `opium13b` in `APVNissewaard2020.H2.art2_30_gesloten`.
- Gekoppeld: APV 2:41 lid 2 (`APVNissewaard2020.H2.art2_41_lid2_gesloten` gebruikt `Sluitingsbesluit.geslotenOp`). APV 2:28b lid 2 onder e: `Sluitingsbesluit.geslotenGeweest` (begin = drie jaar voor de aanvraag, eind = de aanvraag).
- Koppelpunt APV 2:74–2:74c (`APVNissewaard2020.H2.Drugswaar`): `art2_3_middel (w : Waar)` voor "middelen als bedoeld in de artikelen 2 en 3"; "daarop gelijkende waar" blijft een feit van de APV.
- Koppelpunt APV 3:7 lid 1 onder h en i: een veroordeling "wegens overtreding van bepalingen bij of krachtens de Opiumwet" noemt een `Strafbepaling`; `art13_misdrijf` levert het veld `misdrijf` van `APVNissewaard2020.H3.Veroordeling`. Gekoppeld in `APVNissewaard2020.H3.Feit.misdrijf` en `Feit.genoemdInOnderI`.
- Niet onderzocht: of op 9 februari 2024 een ministeriële aanwijzing op grond van art. 3a lid 5 gold (feiten `spoedaanwijzingArt2`/`Art3`). De generieke groepen onder lijst I zijn een feit (`groepLijstI`). Grote hoeveelheid (art. 11 lid 5) staat in een AMvB en is een feit van `Schuld`. De ontheffingen (art. 6–8i) en handhavingsbevoegdheden (art. 8j–9a) raakt de APV niet.
- APV 2:28b lid 2 e, 2:30 lid 2 en 2:41 lid 2 → art. 13b, bevoegdheid en objecten van sluiting. 2:74–2:74c → art. 2–3 en lijsten I en II; vergelijk de toelichting bij afdelingen 4, 6A, 8 en 11.
- Gekoppeld in `APVNissewaard2020/H2`: 2:30 lid 2 → `art2_30_lid2_opiumwetVoorziet`; 2:28b lid 2 e → `Art2_28b_Sluiting.opiumwet`, `art2_28b_lid2e_eerdereSluiting`.
- APV 3:7 lid 1 i → de overtreden bepalingen bij of krachtens de Opiumwet per uitspraak of strafbeschikking, waaronder art. 2–3 en de strafbepalingen die daaraan zijn gekoppeld.

## Politiewet 2012 en historische Politiewet 1993

- Koppelpunten: `functionarisNationalePolitie : Aanstelling → Bool` ("functionarissen van de Nationale Politie", APV 6:2 lid 1), `art2_ambtenaarVanPolitie` ("politieambtenaar", APV 3:20, 5:13 en 5:33), `art11_12_gezag` en `art13_driehoeksoverleg` (overleg in art. 151b, 151c en 154b [Gemeentewet](../../../Rijk/Gemeentewet/README.md)).
- Koppelen (fase 2): `APVNissewaard2020.H6.Functie.politie` en de parameter `politieambtenaar` van `APVNissewaard2020.H3.art3_20_magVerwijderingsbevelGeven`.
- APV 2:74b lid 3 → art. 2, ambtenaar van politie (`APVNissewaard2020.H2.art2_74b_lid3_bevelPlicht`).
- APV 3:20 → art. 2–3 (politieambtenaar en taak). Het verwijderingsbevel zelf volgt uit APV 3:20; de toezichthouders volgen uit APV 6:2 en eventuele aanwijzingsbesluiten. Gekoppeld in `APVNissewaard2020.H3.art3_20_magVerwijderingsbevelGeven`.
- 5:13 lid 4 h en 5:33 lid 3 a → art. 2–3 (politieambtenaar, taak). Volg de bevoegdheid voor de concrete aanwijzing en de aanwijzingen op basis van APV 6:2.
- 6:2 lid 1 → art. 2–3 en de bepalingen over organisatie, aanstelling en taak voor de kwalificatie ‘functionarissen van de Nationale Politie’. 6:3 → relevante bevoegdheden per politiële taak. Vergelijk de oude verwijzing naar art. 2 Politiewet in de toelichting met de wet op de peildatum.

## Reglement verkeersregels en verkeerstekens 1990

- APV 1:1, ‘motorvoertuig’, ‘parkeren’ en ‘voertuig’.
- APV 1:1 ‘voertuig’, ‘motorvoertuig’ en ‘parkeren’ gebruiken nu `art1_voertuig`, `art1_motorvoertuig` en `art1_parkeren`; de APV-uitzondering voor kleine wagens blijft in hoofdstuk 1.
- Bewezen: elk motorvoertuig en elke bromfiets is een voertuig, een bromfiets is geen motorvoertuig, een gehandicaptenvoertuig is geen van beide, elk motorvoertuig is een Wvw-motorrijtuig. Daarmee is de aanname `Vervoermiddel.samenhangend` in APV 1:1 een stelling geworden (`Vervoermiddel.altijdSamenhangend`).
- APV 4:6b, 4:7 en 4:13 lid 1 b → via APV 1:1 art. 1, ‘motorvoertuig’, ‘voertuig’ en ‘parkeren’ (gekoppeld via `H1.Vervoermiddel.rvv`). Voertuigkwalificaties volgen de toestand die op 9 februari 2024 gold.
- 4:6c → art. 1, trefwoord ‘vrachtauto’ (`H4.art4_6c_vrachtauto` past `art1_vrachtauto` toe). Het bepalingsteken ‘onder a’ is verouderd.
- 5:2–5:11 en 5:32–5:33 → via APV 1:1 relevante definities in art. 1, waaronder parkeren, voertuig en motorvoertuig.
- 5:8a → art. 1 vrachtauto (`art1_vrachtauto`); 5:10 → art. 1 rijbaan (`H5.art5_10_nietRijbaan`).
- 5:33 lid 3 a → art. 29 lid 1 (`H02/Signalen.lean`; `H5.art5_33_lid3a_dienst`). Interpretatiekeuze: APV "geneeskundige hulpverlening" = RVV "spoedeisende medische hulpverlening"; letterlijk is de APV ruimer.
- De parkeer- en stilstaanverboden van art. 23–24 (§ 9–10) zijn niet uitgewerkt; vergelijk ze met APV 5:2–5:10 op overlap.

## Regeling aanwijzing consumentenvuurwerk

- Koppelpunt: `Vuurwerkbesluit.art2_1_1_aangewezen` ([Vuurwerkbesluit](../../../Rijk/Vuurwerkbesluit/README.md)) gebruikt `art2_aangewezen`; APV 2:71 koppelt via dat besluit.
- APV 2:71 via Vuurwerkbesluit art. 2.1.1 → aanwijzingsartikelen en bijlagen per categorie; bewaar het onderscheid tussen de aangehaalde categorieën en de concreet aangewezen soorten.

## Regeling geluidproduktie sportmotoren

- 5:32 lid 3 via het besluit: alleen nodig voor de vraag of art. 2 onder a van het besluit is overtreden, niet voor de vraag of het besluit voorziet.

## Regeling kabelvliegers en kleine ballons

- Alleen opgenomen voor de uitleg van "luchtvaartuig" in de [Wet luchtvaart](../../../Rijk/WetLuchtvaart/README.md) (APV 4:9b lid 3): `art1b_ballonIsLuchtvaartuig`. Met die uitleg is 4:9b leeg (`APVNissewaard2020.H4.art4_9b_lid3_regelingKleineBallons`).

## Regeling optische en geluidssignalen 2009

- **Koppelpunt** voor 5:33 lid 3 a: `art29_dienst` geeft de `RVV1990.Art29_Dienst` met de aanwijzing uit deze regeling. Gekoppeld in `APVNissewaard2020.H5.art5_33_lid3a_dienst`: `Art5_33_Gebruik.andereDienst` draagt een `Dienst`.
- De aanwijzingen op naam in onderdeel a, i, k en l (Rode Kruis, DJI, KNBRD, Defensie) zijn niet gepubliceerd in de regeling en dus invoer. Art. 3–7 (richtlijnen, uitvoering van de signalen, geel licht) zijn niet uitgewerkt; de APV gebruikt ze niet.
- 5:33 lid 3 a via art. 29 lid 1 RVV 1990 → art. 1 (aangewezen hulpverleningsdiensten); volg eventuele afzonderlijke ministeriële aanwijzingen en de wettelijke definities per dienst.

## Regeling voertuigen

- 5:8 lid 3 onder c → art. 1.1 (kampeerwagen), gekoppeld in `APVNissewaard2020.H5.Art5_8_Situatie.kampeervoertuig`.

## Regeling wapens en munitie

- Nodig voor de [Wet wapens en munitie](../../../Rijk/WetWapensEnMunitie/README.md) art. 2 lid 1 en 27, en zo voor APV 2:50a lid 3, 2:73a lid 5 en 2:73b lid 3.

## Scheepvaartverkeerswet

- **Koppelpunt** voor 5:24 lid 4: `art5_voorziet` op een `Voorwerp` is gekoppeld in `APVNissewaard2020.H5.art5_24_lid4_voorzien`. De wet zelf regelt alleen verkeerstekens; steigers en meerpalen niet (`art5_steiger`). Regels krachtens art. 4 lopen via het [Binnenvaartpolitiereglement](../../../Rijk/Binnenvaartpolitiereglement/README.md), dat de APV apart noemt.
- Besluit administratieve bepalingen scheepvaartverkeer: alleen procedure voor verkeersbesluiten, geen afhankelijkheid van de APV-normen; niet uitgewerkt.
- 5:24 lid 4 en toelichting bij de waterafdeling → art. 1–4 en 42 (begrippen, bevoegd gezag, doelen, regels en lokale regelruimte). Volg het Vaststellingsbesluit BPR, het BPR en het Besluit administratieve bepalingen scheepvaartverkeer.

## Telecommunicatiewet

- APV 2:11 lid 3 → hoofdstuk 5, in het bijzonder art. 5.2 en 5.4 (gedoogplicht en instemmingsbesluit voor kabelwerkzaamheden). **Koppelpunt:** `art5_4_voorziet` op een `Kabelwerk` is gekoppeld in `APVNissewaard2020.H2.art2_11_lid3_uitgezonderd`. Bewezen: de wet voorziet ook als de instemming ontbreekt (`voorziet_zonderInstemming`) en nooit voor nutsleidingen (`voorziet_geenNutsleiding`), zoals de toelichting zegt.
- 5:24 lid 4 → hoofdstuk 5 (kabels) in openbare wateren (`Grond.water`). **Koppelpunt:** `art5_4_voorziet` is gekoppeld in `APVNissewaard2020.H5.art5_24_lid4_voorzien`. De uitvoeringsregels staan in de [Telecommunicatieverordening Nissewaard](../TelecommunicatieverordeningNissewaard/README.md).

## Uitvoeringsbesluit ex artikel 437, eerste lid, van het Wetboek van Strafrecht

- Gekoppeld: APV 2:32, 2:66, 2:67 en 2:68 → `art1_aangewezen`, in `APVNissewaard2020/H2/HelingEnVuurwerk.lean` en `APVNissewaard2020/H2/OpenbareInrichtingen.lean`.
- APV 2:32 en 2:66 (via art. 437 lid 1 Sr) en 2:67–2:68 (via 2:66) → art. 1, categorieën aangewezen handelaren; art. 2 voor samenhang met het inkoopregister. Besluit van 6 januari 1992, de geconsolideerde tekst op 9 februari 2024 is vastgelegd.
- Gekoppeld in `APVNissewaard2020/H2`: 2:32 → `art2_32_overtreding`.

## Vaststellingsbesluit Binnenvaartpolitiereglement

- De koppelpunten voor de APV gebruiken dit toepassingsgebied: [Samenloop/Binnenvaartpolitiereglement](Samenloop/Binnenvaartpolitiereglement.lean).
- 5:24 lid 4, 5:25 lid 3, 5:28 lid 2 en 5:30 lid 2 via BPR → art. 1–2 en 5 (vaststelling, geografisch toepassingsgebied en bevoegde autoriteit), met vaarweg en aanlegplaats per dossier.

## Verklaring betalingsgedrag nakoming fiscale verplichtingen

- Koppelpunt APV 3:6 lid 2 onder i: `voldoetAanAanvraag`, voor `overgelegd .i` in `APVNissewaard2020.H3.art3_6_Aanvraag`. Gekoppeld in `APVNissewaard2020.H3.art3_6_lid2_voldoet`.
- “Actueel” is een open norm van de APV en blijft een parameter.

## Verordening (EG) nr. 765/2008

- APV 3:15 lid 2 c → art. 30 en bijlage II in `H04/Markering.lean` (`art30_geldig`), gebruikt door [Verordening (EU) 2017/745](../../../Europa/VerordeningMedischeHulpmiddelen/README.md). Bron: consolidatie van 16 juli 2021.

## Verordening (EU) 2017/745 betreffende medische hulpmiddelen

- APV 3:15 lid 2 c → art. 20 en bijlage VIII regel 15 in `H02/CEMarkering.lean` (`condoomMetGeldigeCEMarkering`, `voldoendeCondooms`). Bron: consolidatie van 20 maart 2023. Gekoppeld in `APVNissewaard2020.H3.art3_15_lid2_c`.

## Verordening nautisch beheer Zuid-Holland 2022

- APV 2:23 lid 2 → **koppelpunt** `art6_art7_voorziet` (`H01/NautischBeheer.lean`). Toepassingsbereik: `art3_vanToepassing`; nautisch beheerder: `art4_nautischBeheerder`, via de [Scheepvaartverkeerswet](../../../Rijk/Scheepvaartverkeerswet/README.md).
- Interpretatiekeuze: regels *krachtens* art. 4 lid 2 en 3 tellen niet mee, omdat APV 2:23 "voorzien door" zegt. Of zulke regels bestaan is niet onderzocht.

## Vreemdelingenbesluit 2000

- APV 3:6 lid 2 h en lid 3, 3:7 lid 1 g en 3:14 lid 1 b → `vrijeTermijn` en art. 3.1 leveren de feiten voor `Vreemdelingenwet2000.art8_gronden`.
- De verleningsvoorwaarden van hoofdstuk 3 zijn niet uitgewerkt: de APV vraagt alleen naar een verleende titel.

## Vreemdelingenwet 2000

- APV 2:28a lid 2 b → `verblijfstitelNodig` en `art9_document`. Bevinding: een EU-burger zonder duurzaam verblijfsrecht heeft geen verblijfstitel (`unieburger_zonderDocument`).
- APV 2:28a lid 2 c en 2:28b lid 2 c → `WetArbeidVreemdelingen.gerechtigdTotArbeid` en `werktInStrijdMetWavOfVw`.
- Gekoppeld in `APVNissewaard2020/H2`: 2:28a lid 2 b en c → `Art2_28a_Persoon.b`, `Art2_28a_Persoon.c`; 2:28b lid 2 c → `art2_28b_lid2c_illegaleArbeid`.
- APV 3:6 lid 2 h en lid 3 → `verblijfstitelNodig`; 3:7 lid 1 g en 3:14 lid 1 b → `verblijftInStrijd` en `verblijftOfWerktInStrijd`; 3:7 lid 1 i → `art108_strafbaar`. Gekoppeld in `APVNissewaard2020.H3.art3_6_gegevensVolledig`, `Werkzame.strijdVreemdelingenwet` en `Feit.genoemdInOnderI`.

## Vrijstellingenbesluit Winkeltijdenwet

- Berust op art. 8 van de [Winkeltijdenwet](../../../Rijk/Winkeltijdenwet/README.md). De APV noemt het besluit niet, maar APV 2:29 lid 7 geeft een inrichting in een winkel de sluitingstijden van die winkel, en die hangen van dit besluit af.
- Gekoppeld in `APVNissewaard2020/H2`: 2:29 lid 7 → `art2_29_lid7_vrijgesteldeWinkel` (een inrichting in een vrijgestelde winkel heeft geen sluitingstijd).

## Vuurwerkbesluit

- Koppelpunt APV 2:71: `art2_1_1_aangewezen (a : PyrotechnischArtikel)` zit in `APVNissewaard2020.H2.art2_71_consumentenvuurwerk`; het begrip is gelijk aan dat van art. 1.1.1 (`art2_71_isVuurwerkbesluit`). De verkoopdagen en het afsteektijdvak zijn vergeleken in `art2_72_heleJaar` en `art2_73_fopEnSchertsHeleJaar`.
- Koppelpunt APV 4:6 lid 3: `afsteken_voorziet (f : Afsteken)` is gebruikt in `APVNissewaard2020.H4.Art4_6_Situatie.vuurwerkbesluit`. Het besluit voorziet als art. 2.3.6 (particulier) of art. 3B.1 (bedrijfsmatig) het afsteken regelt, ook binnen het toegestane tijdvak.
- Niet uitgewerkt, omdat de APV het niet raakt: art. 1.2.5–1.2.6 en 1.3–1.4 (vervoer, reclame, meldingen, registratie), hoofdstuk 1A (conformiteit), 3A en 3B.2–3B.8. Verwijzingen naar het Besluit activiteiten leefomgeving (verkoopruimte, opslag) zijn feiten in `Verkoop`.
- APV 2:71 → art. 1.1.1 en 2.1.1, categorieën en delegatie voor aanwijzing consumentenvuurwerk. Toelichting 2:71–2:73 → ook hoofdstuk 2 (verstrekking, verkoopdagen en landelijke gebruiksregels).
- APV 4:6 lid 3 → toepasselijke bepaling over het betrokken vuurwerk en de betrokken handeling, waaronder art. 2.3.6 over afsteken. Volg de definities en rechtstreekse uitvoeringsregels.

## Waterschapsverordening Hollandse Delta

- APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4, bij een weg → **koppelpunt** `art5_45_regelsGesteld` (`H05/Wegen.lean`), met `art5_12_vergunningplicht` voor uitwegen en `art5_46_vergunningplicht` in het algemeen.
- APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3 en 2:46 lid 2, bij een waterstaatswerk → **koppelpunt** `art1_8_art2_124_regelsGesteld` (`H02/Waterstaatswerken.lean`).
- Of rijden zonder rubberbanden over een berm (APV 2:46) "gebruik in strijd met het doel" van de weg is (art. 5.46 lid 1), is een oordeel over de feiten.
- De begrenzing (bijlage III) is alleen als geografisch informatieobject beschikbaar; de ligging is een feit. Niet uitgewerkt zijn hoofdstuk 3, 4 en 6 en de afdelingen van hoofdstuk 2 en 5 die geen APV-norm raken.
- 5:24 lid 4 en 5:25 lid 3 → **koppelpunt** `art1_8_art2_124_regelsGesteld` is gekoppeld in `APVNissewaard2020.Beperkingengebiedactiviteit.regelsWaterstaatswerk`. Steigers: `art2_2_vergunningplicht`; ook een steiger die alleen gemeld hoeft te worden is geregeld (`art2_4_gemelde_steiger`).

## Wegenverkeerswet 1994

- APV 1:1, ‘weg’ en ‘bromfiets’.
- APV 1:1 ‘bromfiets’ gebruikt `art1_lid1_e_bromfiets`. Bewezen: een bromfiets zonder kentekenbewijs als bromfiets is een motorrijtuig; een e-bike is geen motorrijtuig; een gehandicaptenvoertuig is alleen bromfiets via het kentekenbewijs.
- Onder e, subonderdeel d maakt elk elektrisch motorrijtuig tot 25 km/h zonder EU-typegoedkeuringsplicht tot bromfiets, ook een elektrische kruiwagen (APV-bevinding H1 nr. 20). Werk hoofdstuk IIA (art. 20b–20h, aanwijzing van zulke bromfietsen) uit.
- APV 2:19 lid 3 is gekoppeld (`art2_19_lid3_uitzondering`). Bewezen: bij een scherp voorwerp dat gevaar op een weg kan veroorzaken gaat art. 5 voor en geldt 2:19 niet (`art2_19_lid3_art5_gaatVoor`). 2:19 houdt dus alleen betekenis waar geen gevaar kan ontstaan of waar het pad geen weg is.
- **Koppelpunt** voor APV 2:11 lid 3 en 2:19 lid 3 (gekoppeld: `APVNissewaard2020.H2.art2_11_lid3_uitgezonderd`, `APVNissewaard2020.H2.art2_19_lid3_uitzondering`) en 2:47 lid 2 (`wvw5`): `art5_verboden` op een `Art5_Gedraging`. Omdat art. 5 een gevaarzettingsdelict is, wijkt de APV al als gevaar of hinder op de weg mogelijk is (`art5_mogelijkGevaar_volstaat`), en nooit buiten de weg (`art5_alleenOpDeWeg`).
- APV 4:6b en 4:13 lid 1 b → via APV 1:1 art. 1 lid 1 e (‘bromfiets’). 4:7 en 4:13 lid 1, en toelichting 4:15 → art. 1 lid 1 b (‘weg’). Toelichting 4:6b en 4:7 → ruimte voor aanvulling door de APV, mede art. 2 en 2a.
- 5:2–5:12 en 5:32–5:33 → via APV 1:1 art. 1 lid 1 b en e (weg, bromfiets waar gebruikt). Deze artikelen gebruiken `H1.art1_1_weg` en `H1.art1_1_bromfiets`, die nu op art. 1 steunen.
- 5:15 lid 3 a → art. 5 (`art5_15_overtreding`: valt de gedraging onder art. 5, dan is het ventverbod niet overtreden).
- 5:33 → art. 18 lid 1 (`art18_lid1_bevoegd`): op gemeentelijke wegen neemt het college de verkeersbesluiten.

## Wegenwet

- De rest (leggers art. 27–48, overdracht en verval van onderhoud art. 18–26, tol art. 52–54) is niet uitgewerkt; de APV gebruikt die niet. Of een onderhoudsplicht is vervallen (art. 23) is invoer via `Onderhoud.volgensLegger`.
- APV 2:11 lid 3 (en toelichting 2:11–2:12) → openbare wegen en onderhoud (art. 4 e.v., art. 14 e.v.). **Koppelpunt:** `art14_art17_voorziet` op een `Wegwerk` is gekoppeld in `APVNissewaard2020.H2.art2_11_lid3_uitgezonderd`. APV 2:12 kent geen uitzondering voor de Wegenwet.
- Interpretatiekeuze: de Wegenwet kent geen verbod of vergunning voor wegwerk. "Voorzien" lezen we als: het werk aan een openbare weg valt onder de onderhouds- of zorgplicht (art. 15–17) of onder de duldplicht voor aansluitingen en verkeersvoorwerpen (art. 14 lid 3 onder II en III). Art. 14 lid 3 onder I ("alle werken tot onderhoud of verbetering") noemt geen uitvoerder; letterlijk gelezen mocht iedereen de weg zonder APV-vergunning verbeteren. Het koppelpunt eist daarom een onderhouder of zorgplichtige.

## Wet algemene bepalingen omgevingsrecht

- De overige verwijzingen hieronder staan alleen in de toelichting van de APV en zijn geen afhankelijkheid van de normen; niet uitgewerkt.

## Wet arbeid vreemdelingen

- APV 2:28a lid 2 c → `gerechtigdTotArbeid`; 2:28b lid 2 c → `art2_lid1_overtreding` en `werktInStrijdMetWavOfVw`.
- Gekoppeld in `APVNissewaard2020/H2`: 2:28a lid 2 c → `Art2_28a_Persoon.c`; 2:28b lid 2 c → `art2_28b_lid2c_illegaleArbeid`.
- APV 3:7 lid 1 i: alleen het negeren van een bevel tot staken (art. 17b lid 6) is strafbaar, via art. 1 onder 1° van de [WED](../../../Rijk/WetEconomischeDelicten/README.md).
- APV 3:7 lid 1 g en 3:14 lid 1 b → `student_alleenWav`: wie rechtmatig verblijft maar zonder tewerkstellingsvergunning werkt, verblijft niet in strijd met de Vreemdelingenwet 2000. Beide APV-bepalingen noemen de Wav niet.

## Wet basisregistratie personen

- Koppel de APV (`APVNissewaard2020/H3`) aan `art1_1_o_woonadres` en `art1_1_q_adres` waar de toelichting bij 3:8a inschrijving als aanwijzing voor bewoning gebruikt.
- Gekoppeld in `APVNissewaard2020/H2`: 2:37b lid 4 b → `Art2_37b_EigenWoning.ingeschreven`.

## Wet bevordering integriteitsbeoordelingen door het openbaar bestuur

- Gekoppeld: APV 3:7 lid 5 a in `APVNissewaard2020/H3/Vergunning.lean`: `art3_9_Grond.bibob` draagt een `Beoordeling` en telt als `art3_intrekkingMogelijk` geldt (`APVNissewaard2020.H3.art3_7_lid5_a_relevant`).
- APV 3:7 lid 5 a → art. 3 (eerder Bibob-intrekkingsbesluit). Toelichting 3:7 en 3:9 → art. 3 en 7 lid 1 (zelfstandige bevoegdheid tot weigering en intrekking).

## Wet op de economische delicten

- Gekoppeld: APV 6:1 lid 3 in `APVNissewaard2020/H6/Strafbepaling.lean` (`art6_1_lid3_economischDelict`).
- Met welk belang het APV-verbod is gesteld, is invoer. Bij een belang uit art. 1a onder 1° is het maximum zes jaar bij opzet, bij andere belangen twee jaar.
- Gekoppeld: APV 3:7 lid 1 h en i gebruiken `Voorschrift.feitsoort`. Van de Wav is alleen art. 17b lid 6 strafbaar; een overtreding van de Alcoholwet is nooit een misdrijf (`alcoholwet_nooitMisdrijf`).
- 6:1 lid 3 → art. 1a, 2 en 6 voor de exacte kwalificatie, de koppeling met de Omgevingswet, opzet en sanctie op 9 februari 2024. Onderscheid dit van de verwijzingsgebreken bij APV 2:10 lid 2 d en 2:11 lid 2. Volg ook de historische WED/Wabo bij de toelichting.

## Wet geluidhinder

- Koppelpunt APV 4:5 lid 1 c: `art1_geluidsgevoeligeRuimte (r : Ruimte)` is gebruikt in `APVNissewaard2020.H4.art4_5_lid1c_ruimte`. `art1_woning` gebruikt het [Besluit geluidhinder](../../../Rijk/BesluitGeluidhinder/README.md) (met de uitzonderingen van art. 1.3) en het [Activiteitenbesluit](../../../Rijk/ActiviteitenbesluitMilieubeheer/README.md) ("gevoelige gebouwen").
- APV 4:5 lid 1 c → art. 1 (geluidsgevoelige ruimte in een woning). Volg ook de categorieën gevoelige gebouwen en terreinen waar art. 1.1 Activiteitenbesluit een koppeling legt.

## Wet justitiële en strafvorderlijke gegevens

- Koppelen (fase 2): APV 2:28a lid 2 h in `APVNissewaard2020/H2/OpenbareInrichtingen.lean` → `vogDatums` vervangen door een lijst `Verklaring`.
- APV 2:28a lid 2 h → art. 28 e.v., verklaring omtrent het gedrag; de termijn van drie maanden komt uit de APV.
- Gekoppeld in `APVNissewaard2020/H2`: 2:28a lid 2 h → `Art2_28a_Persoon.h`.

## Wet luchtvaart

- Koppelpunt APV 4:9b lid 3: `art1_1_luchtvaartuig (v : Voorwerp)` is gebruikt in `APVNissewaard2020.H4.art4_9b_overtreding`. Een ballon heeft draagkracht `.opwaarts`; een feest- of wensballon geldt daar standaard niet als `toestel` (interpretatiekeuze).
- APV 4:9b lid 3 → art. 1.1 lid 1 (‘luchtvaartuig’). Volg de kwalificatie voor bemande ballonnen en andere concrete toestellen. De APV gebruikt de term ‘vaartuigen’.

## Wet milieubeheer

- Koppelpunt `art1_1_lid4_inrichting (b : Bedrijvigheid)`, met de aanwijzing uit het [Besluit omgevingsrecht](../../../Rijk/BesluitOmgevingsrecht/README.md); `art1_1_lid4_eenInrichting` voor samenhangende installaties. Gebruikt in `APVNissewaard2020.H4.art4_1_inrichting` (4:1) en `APVNissewaard2020.H4.buitenInrichting` (4:6, 4:6a, 4:13); verder in `APVNissewaard2020.H2.art2_60_overtreding` (2:60) en `APVNissewaard2020.H5.Art5_34_Situatie.binnenInrichting` (5:34).
- Koppelpunt `voorziet (t : Tekst) (s : Situatie)`: gebruikt bij 5:5 (tekst `.december2023`), 2:29 en 5:25 (tekst `.februari2024`) en 2:73a en 2:73b (de tekst van de dag, `APVNissewaard2020.H2.wmVoorziet`).
- Niet gemodelleerd: hoofdstuk 8 (grondslag voor AMvB's, zie het [Activiteitenbesluit](../../../Rijk/ActiviteitenbesluitMilieubeheer/README.md)), het inzamelen en vervoeren van bedrijfs- en gevaarlijke afvalstoffen (art. 10.36–10.55) en de afvalstoffenverordening (art. 10.23–10.26). Daar steunt geen APV-regel op.
- APV 2:29 lid 9, 2:73a lid 5 en 2:73b lid 3 → bepaal per situatie toepasselijke Wm-regels op peildatum of overgangsrecht. 2:60 lid 1 → art. 1.1 (inrichting) in de historische tekst van 31 december 2023. Toelichting bij 2:25 en 2:29 → ook vroegere onderliggende milieuregels.
- Gekoppeld in `APVNissewaard2020/H2`: 2:29 lid 9 → `art2_29_lid9_wmVoorziet`, `art2_29_lid9_geenAfvalstof`.
- APV 4:1, 4:6, 4:6a en 4:13 lid 1 → art. 1.1, ‘inrichting’, tekst op 31 december 2023. Volg de historische afbakening, aangewezen categorieën en samenhang met het Activiteitenbesluit.
- 5:5 lid 2 → toepasselijke historische afvalregels, incl. art. 1.1 en hoofdstuk 10. 5:34 lid 1 → art. 1.1 inrichting, eveneens op 31 december 2023. 5:25 lid 3 → bepaal de toepasselijke regel volgens de Wm op 9 februari 2024. Toelichting 5:34 → art. 10.2 en 10.63 lid 2, vergelijk de peildata vóór en na inwerkingtreding van de Omgevingswet en volg omgevingsrechtelijke uitvoeringsregels. Gekoppeld in `APVNissewaard2020.H5` (`VuurEnAs.lean`, `Water.lean`, `Parkeren.lean`).

## Wet op de identificatieplicht

- Gekoppeld: APV 3:6 lid 2 g en lid 3 (`APVNissewaard2020.H3.art3_6_lid2_voldoet`).
- Koppelen (fase 2): APV 2:28a lid 2 a → vervang de vlag voor het identiteitsbewijs door een `Document` met `art1_identiteitsbewijs`.
- 5:13 lid 4 b: de APV vraagt alleen dat de collectant zich kan legitimeren en noemt deze wet niet. Art. 1 is daar geen afhankelijkheid van de norm.
- APV 2:28a lid 2 a → art. 1, geldige identiteitsdocumenten voor exploitant en leidinggevenden.
- Gekoppeld in `APVNissewaard2020/H2`: 2:28a lid 2 a → `Art2_28a_Persoon.a`.
- APV 3:6 lid 2 g en lid 3 → art. 1 (geldig identiteitsbewijs voor exploitant en beheerder).
- 5:13 lid 4 b → art. 1 als mogelijke invulling van kunnen legitimeren; licht de bewijsmaatstaf voor collectanten toe. 5:13 lid 4 h → volg Politiewet 2012 en de bevoegdheid van de ambtenaar.

## Wet op de kansspelen

- Koppelpunten: `art1_kansspel` (2:24 lid 1 d); `speelgelegenheid_voorziet` voor `wokVoorziet` in `APVNissewaard2020.H2.art2_39_verboden`; `art30_d_hoogdrempelig`, `art30_e_laagdrempelig` en `art30c_lid2_aantal` (2:40, met bewijs `art30c_aantal_per_inrichting`); `art30_c_kansspelautomaat` (2:38a afdeling 7).
- De aanwijzing van laagdrempelige inrichtingen bij AMvB (art. 30c lid 3) en de afzonderlijke kansspelvergunningen (titels Ia–IVa, Vb) zijn niet uitgewerkt: APV 2:39 vraagt alleen of de wet voorziet.
- APV 2:24 lid 1 d → art. 1 en bijzondere kansspelregimes. 2:38a lid 2 (afdeling 7), 2:39 lid 2 en 2:40 → art. 30 (kansspelautomaat, hoog- en laagdrempelige inrichting), 30b–30c (aanwezigheidsvergunning en aantallen).
- Gekoppeld in `APVNissewaard2020/H2`: 2:38a lid 2 (afdeling 7) → `art2_38a_2_lid2_betekenis`; 2:39 lid 2 → `art2_39_verboden`; 2:40 → `art2_40_toegestaan` (`art2_40_volgt_art30c`).

## Wet op de lijkbezorging

- 5:35 → `asVolgensWet` en `art66b_permanentTerrein`; 5:36 lid 3 → `zorgdragendeNabestaande`, in `H04/As.lean` (art. 58–60, 66a en 66b). Bron: toestand 1 januari 2022, geldend op 9 februari 2024. Gekoppeld in `APVNissewaard2020.H5` (`VuurEnAs.lean`).

## Wet openbare manifestaties

- APV 1:1, ‘openbare plaats’.
- APV 2:3 lid 1 gebruikt de Wom voor betogingen en samenkomsten, inclusief de eenmalige kennisgeving van een reeks onder art. 3 lid 2. De bestaande APV-functies bepalen de termijn en de vereiste gegevens.
- De Lean-modules modelleren de beperkingsgronden, voorschriften, beëindigingsgronden en overtredingen uit art. 2–11. Zie ook de toelichting bij APV 2:3 en 2:77. De belangenafweging en de kwalificatie van de concrete manifestatie worden aangeleverd.
- APV 2:1 lid 5 neemt een `Manifestatie` (`APVNissewaard2020.H2.art2_1_lid5_uitgezonderd`); welke soort het is, is een feit.
- APV 2:24 leden 1 e en 2 c nemen een `Manifestatie` (`APVNissewaard2020.H2.Art2_24_Activiteit.manifestatie`).
- APV 3:18 a, 3:19 en 3:21 lid 2 → via APV 1:1 art. 1 leden 1–2 (openbare plaats). Volg art. 6 lid 2 Grondwet voor de uitzondering.
- APV 4:6 lid 3 → [Voorziening](../../../Rijk/WetOpenbareManifestaties/H04/Voorziening.lean): `Situatie.voorziet`, gebruikt in `APVNissewaard2020.H4.art4_6_lid3_uitgezonderd`. De wet voorziet zodra art. 3, 4, 8 of 10 op de situatie van toepassing is, ook zonder concrete maatregel (interpretatiekeuze).
- 4:8 en toelichting, en toelichting 4:15 → via APV 1:1 art. 1 leden 1–2 (openbare plaats), inclusief verwijzing naar art. 6 lid 2 Grondwet.
- 5:14, 5:17 en 5:36 lid 1 a gebruiken de kwalificatie openbare plaats → art. 1 leden 1–2 via APV 1:1. Volg art. 6 lid 2 Grondwet.

## Wet ruimtelijke ordening

- 5:18 lid 3 → art. 3.1, 3.7, 3.38 en 6.12 (bestemmingsplan, voorbereidingsbesluit, beheersverordening en exploitatieplan) op 31 december 2023. Volg hun voortgezette werking via de [Invoeringswet Omgevingswet](../../../Rijk/InvoeringswetOmgevingswet/README.md).

## Wet vervoer gevaarlijke stoffen

- Koppelpunt APV 2:73b lid 3: `art2_vanToepassing (v : Vervoer)` zit in `APVNissewaard2020.H2.art2_73b_lid3_voorzien`; in een auto geldt 2:73b nooit (`art2_73b_inAuto`). Voor carbid is er `carbid`.
- APV 2:73b lid 3, en toelichting 2:71 → art. 1–3 (bereik, handelingen en uitvoeringsregels), gevolgd door het Besluit vervoer gevaarlijke stoffen waar relevant.

## Wet wapens en munitie

- Koppelpunt APV 2:50a lid 3, 2:73a lid 5 en 2:73b lid 3: `voorwerp_voorziet (v : Voorwerp)` is gekoppeld in `APVNissewaard2020.H2.art2_50a_overtreding`, `art2_73a_lid5_voorzien` en `art2_73b_lid3_voorzien`.
- Niet uitgewerkt: munitie (art. 2 lid 2; de APV spreekt van voorwerpen), hulpstukken en onderdelen (art. 3), handel, in- en uitvoer en overdracht (art. 9–20b, 31–32b), art. 50–52 (alleen in de toelichting bij APV 2:76) en de straffen (art. 54–56).
- APV 2:50a lid 3, 2:73a lid 5 en 2:73b lid 3 → art. 2 (categorieën), 13, 26 en 27 (handelingen met wapens), en eventuele toepasselijke uitvoeringsregels. Toelichting bij 2:76 → art. 50–52 voor de verhouding tot de veiligheidsrisicogebieden.

## Wetboek van Strafrecht

- Koppelpunt: `Situatie.voorziening` en `Situatie.voorziet` berekenen uit de feiten welke bepalingen van Boek 2 en van art. 427 en 429 vervuld zijn.
- Gekoppeld: APV 2:11 lid 3 en 2:23 lid 2 met `Situatie.voorziet` (`APVNissewaard2020.H2.art2_11_lid3_uitgezonderd`, `APVNissewaard2020.H2.art2_23_lid2_uitgezonderd`). APV 5:24 lid 4 en 5:28 lid 2 zijn in hoofdstuk 5 gekoppeld. APV 3:7 lid 1 c en 3:9 lid 2 h zijn gekoppeld: `APVNissewaard2020.H3.Veroordeling.geweldZeden`.
- Koppelpunt APV 2:73a lid 5 en 2:73b lid 3: `Situatie.voorziet`, gebruikt in `art2_73a_lid5_voorzien` en `art2_73b_lid3_voorzien`.
- APV 2:17 lid 2 → art. 427, aanhef en onder 1° of 3° (`art2_17_lid2_srVoorziet`, `art2_17_wijkt_voor_427`). 2:32 en 2:66 → art. 437 leden 1 en 2 (`Art437_Aanwijzing`, ingevuld door [UitvoeringsbesluitArt437](../../../Rijk/UitvoeringsbesluitArt437/README.md)). 2:47 lid 2 → art. 424, 426bis en 431 (`art2_47_wijkt_voor_431`). 2:67–2:68 → art. 437ter lid 1 (`art2_67_2_68_strafbaar_via_437ter`; lid 2 is strenger dan 2:68 a: `art2_68_a_ruimerDan437ter`). 2:73 lid 3 → art. 429, aanhef en onder 1° (`art2_73_lid3_voorzien`).
- APV 2:11 lid 3 en 2:23 lid 2 → het hele wetboek, als `Voorziening` (lijst van vervulde delictsomschrijvingen); voorbeeld: art. 427 onder 6° bij versperring van een ijsvlakte op een openbare waterweg (`art2_23_wijkt_voor_427_onder6`).
- 2:73a lid 5 en 2:73b lid 3 → samenloop met toepasselijke strafbepaling; `Situatie.voorziet`. De volgende artikelen staan alleen in de toelichting en zijn geen afhankelijkheid van een norm. Toelichting 2:1, 2:3, 2:35–2:37, 2:48, 2:50, 2:53–2:55, 2:62 en 2:78 → onder meer art. 138, 139, 143–146, 184, 285b, 424, 425 en 438; 2:66–2:68 → ook art. 416–417ter en 437quater (Boek 2, misdrijven, niet uitgewerkt).
- APV 3:7 lid 1 i en lid 2 b → art. 9 lid 1 a (hoofdstraffen; `art9_lid1_a_geldboete`) en art. 74 lid 2 a (transactie; `art74_lid2_a_geldsomToegestaan`). `APVNissewaard2020.H3.Afdoening.hoofdstraffen` en `APVNissewaard2020.H3.art3_7_lid1_h_zwaar` gebruiken `Straf` en `Hoofdstraf`.
- APV 3:7 lid 1 h en lid 2 a, 3:7 lid 1 c en g, 3:9 lid 2 h en 3:17 lid 2 e → bepaal de toepasselijke strafbare feiten voor geweld, zeden en mensenhandel (Boek 2). Toelichting 3:2 → art. 273f lid 1 onder 3° en 5° (begrip prostitutie).
- 5:34 lid 5 → art. 429 onder 1° en 3° (`Art5_34_Situatie` gebruikt `Art429_Onder1` en `Art429_Onder3`; `art5_34_wijkt_voor_429_onder3`).
- 5:24 lid 4 en 5:28 lid 2 → selecteer toepasselijke strafbepaling, in het bijzonder art. 162–163 en 427 onder 6 uit toelichting 5:24 (art. 427 onder 6° is uitgewerkt) en art. 350–351 bij beschadiging waar relevant. Toelichting 5:13 → vergelijk art. 435e en historische rechtspraak voor besloten kring en gedrukt materiaal. Gekoppeld in `APVNissewaard2020.H5` (`Water.lean`).
- 6:1 leden 1–2 → art. 23 (boetecategorieën: `boetecategorieen2024`, `art6_1_bedragen_peildatum`: € 5.150 en € 515), art. 18 (`art6_1_binnen_sr`), art. 9 lid 2 (taakstraf alleen bij lid 1: `art6_1_taakstraf`). Toelichting 6:1 → art. 437ter: 2:66–2:68 staan niet in 6:1 en worden via art. 437ter gestraft (`art6_1_heling_via_437ter`).
- 6:1 → art. 1 en 91 zijn uitgewerkt maar nog niet aan APV 6:1 en 6:6 gekoppeld (werking van strafbepalingen in de tijd; vergelijk de overgangsbepaling). Toelichting 6:1 → art. 426 (historische rechtspraak) nog uit te werken. Bij verordening strafbaar gestelde feiten zijn overtredingen: art. 154 lid 4 van de [Gemeentewet](../../../Rijk/Gemeentewet/README.md).

## Wetboek van Strafvordering

- Gekoppeld: APV 3:7 lid 1 c, h en i, lid 2 a en 3:9 lid 2 h in `APVNissewaard2020/H3/Vergunning.lean` (`APVNissewaard2020.H3.Afdoening.onherroepelijkOp`).
- Gekoppeld: APV 6:2 en 6:3 in `APVNissewaard2020/H6/Slotbepalingen.lean` (`Persoon.functie`, `Persoon.belastMetOpsporing` met `art141_opsporingsambtenaar`).
- APV 3:7 lid 1 h–i en lid 2 a → art. 257a e.v. (strafbeschikking), toepasselijke regels voor onherroepelijkheid en boek 6 voor het bevel tot tenuitvoerlegging. Volg ook de fiscale strafbeschikking via art. 76 AWR.
- 6:2–6:3 → art. 141–142 (opsporingsambtenaren en taakbereik), toepasselijke regels voor opsporing in woningen en art. 552 voor de bijzondere helingscontext genoemd in de toelichting. Volg Besluit buitengewoon opsporingsambtenaar en afzonderlijke aanwijzingen per persoon of functie.

## Winkeltijdenwet

- APV 2:28 lid 2 a → `nevenactiviteitInWinkel`.
- APV 2:29 lid 7 → `WinkeltijdenNissewaard.winkelGesloten`.
- Gekoppeld in `APVNissewaard2020/H2`: 2:28 lid 2 a → `art2_28_lid2_vrijgesteld`; 2:29 lid 7 → `Art2_28_Locatie.winkelVan`.
- 5:14 lid 2 a → `bezorgingVanuitWinkel`; 5:23 lid 2 → `voortdurendWinkelruimte`. Bevinding: bezorging door een webwinkel zonder toegankelijke winkelruimte valt niet onder de uitzondering (`webwinkel_geenUitzondering`). Gekoppeld in `APVNissewaard2020.H5` (`Verkoopactiviteit.winkelbezorging`, `art5_23_lid2_uitgezonderd`).

## Zondagswet

- "Voorzien" voor APV 4:6 lid 3 en 5:32 lid 3: `art3_voorziet` (zondag in de zin van art. 1 lid 1, hoorbaar op meer dan 200 meter) en `art4_voorziet` (openbare vermakelijkheid onder art. 4 lid 1 of krachtens lid 2). Gekoppeld in `APVNissewaard2020.H4.Art4_6_Situatie.zondagswet` en `APVNissewaard2020.H5.art5_32_lid3_zondagswet`.
- APV 4:6 lid 3 → art. 3–4 en overige toepasselijke bepalingen over hoorbaar geluid en openbare vermakelijkheden. Selecteer de regel per situatie en tijdstip.
- 5:32 lid 3 → art. 3–4 en overige toepasselijke bepalingen over hoorbaar geluid en openbare vermakelijkheden, afhankelijk van rit, tijdstip en locatie.

## Zuid-Hollandse Omgevingsverordening

- **Koppelpunten** (de bijbehorende APV-invoer kan erdoor worden vervangen):
| APV | declaratie | module |
| --- | --- | --- |
| 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2, 2:64 lid 4, 5:6 lid 3, 5:20 lid 1 | `art3_170_regelsGesteld` (gebied: `art2_9_gebied`) | `H03/Wegen.lean` |
| 5:24 lid 4, 5:25 lid 3, 5:28 lid 2, 5:30 lid 2, en 2:10–2:12, 2:46 en 5:20 bij een waterstaatswerk | `art3_157_regelsGesteld` | `H03/Vaarwegen.lean` |
| 4:6 lid 3 | `art3_14_voorzietGeluid` | `H03/Stiltegebieden.lean` |
| 5:33 lid 4 b | `art1_1_toestel` (`art1_1_motorrijtuig_geen_toestel`) | `H03/Stiltegebieden.lean` |
| 4:13 lid 3, 5:34 lid 5 | `art3_37_art3_50_aangewezen` | `H03/Grondwaterbescherming.lean` |
| 2:23 lid 2 | `art15_1_voorzietIjs` | `H15/Overgang.lean` |
- APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4 → afdeling 3.8 (wegen: `art3_178_vergunningplicht`, `art3_179_meldingsplicht`) en 3.7 (vaarwegen: `art3_166_vergunningplicht`).
- 2:23 lid 2 noemt de "Omgevingsverordening Zuid-Holland". Die is ingetrokken (art. 15.1 lid 1). Bevinding: letterlijk gelezen is de verwijzing op de peildatum leeg (`art15_1_letterlijk_leeg`). De opvolger bevat geen ijsregels en geldt alleen op provinciale vaarwegen.
- APV 4:6 lid 3 → afdeling 3.2: stiltegebiedactiviteiten (`art3_16_vergunningplicht`), vrijstellingen (`art3_17_vrijgesteld`) en zorgplicht. Buiten stiltegebieden voorziet de verordening niet in geluid (`art3_14_buiten_stiltegebied`).
- Interpretatiekeuze bij 4:6: een activiteit die art. 3.17 vrijstelt, is ook "voorzien". Anders zou de APV verbieden wat de provincie uitdrukkelijk toelaat.
- APV 4:13 lid 3 → in grondwaterbeschermingsgebieden: opslag van schadelijke stoffen, mest en afval (art. 3.37, 3.44 en 3.50). Voor opslag in het beperkingengebied van een provinciale weg of vaarweg gelden de koppelpunten hierboven.
- 5:6 lid 3 en 5:20 lid 1 → afdeling 3.8. Een standplaats voor handel staat in art. 3.177 lid 1 onder e en heeft een provinciale vergunning nodig.
- 5:24 lid 4, 5:25 lid 3, 5:28 lid 2 en 5:30 lid 2 → afdeling 3.7, met de ligplaatsregels van art. 3.169. Gekoppeld in `APVNissewaard2020.H5` (`Water.lean`).
- 5:33 lid 4 b → bevinding: het begrip toestel (bijlage I) sluit motorrijtuigen uit. "Motorrijtuigen die zijn aangewezen als toestel" bestaan niet, dus `motorrijtuigAangewezenAlsToestel` is altijd onwaar. Rijden met een motorrijtuig buiten de weg is in een stiltegebied wel apart vergunningplichtig (art. 3.16 lid 1 b, `art3_16_crossmotor`).
- 5:34 lid 5 → bevinding: over vuur regelt de verordening alleen het verbranden van *afvalstoffen* in een waterwingebied of grondwaterbeschermingszone (art. 3.50 en 3.51). Overig stoken is niet geregeld. Gekoppeld in `APVNissewaard2020.H5.art5_34_lid5_voorzien`.
- 5:8: de historische provinciale bescherming van landschapsschoon staat alleen in de toelichting en is geen afhankelijkheid van de norm; niet uitgewerkt.
