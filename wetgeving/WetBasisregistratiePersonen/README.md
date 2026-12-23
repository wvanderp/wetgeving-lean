# Wet basisregistratie personen

[Wet BRP op de peildatum](https://wetten.overheid.nl/BWBR0033715/2024-02-09)

- [x] Alle 154 geldende artikelen, bron toestand 1 oktober 2023 (`BWBR0033715_2023-10-01_0.xml`), geldend op 9 februari 2024 (de volgende toestand begint op 12 februari 2025). Art. 4.14 is vervallen.
  - `H01/Algemeen.lean`: art. 1.1–1.15. Begrippen (ingezetene, woonadres, adres, tijdelijk verblijfsadres, overheidsorgaan, derde), doel, verantwoordelijkheden, verplicht gebruik van authentieke gegevens (art. 1.7–1.8), kosten en overleg.
  - `H02/Inschrijving.lean`: art. 2.1–2.26. Inschrijving van ingezetenen, de gegevens van art. 2.7, de rangorde van bronnen (art. 2.8, 2.8a), datums van verblijf, adreswijziging en vertrek, briefadres en aantekeningen.
  - `H02/Mededelingen.lean`: art. 2.27–2.37g. Mededelingsplichten van overheidsorganen in één tabel, terugmelding (art. 2.34) en de ondersteuning bij adresonderzoek met het verbod op discriminatoire selectie (§ 4a).
  - `H02/Burger.lean`: art. 2.38–2.61. Aangifteplichten met termijnvensters, briefadres, wie de plichten draagt en wie ze voor een ander mag vervullen, rechten van de burger, besluiten (art. 2.60) en rechtsgang (art. 2.61).
  - `H02/NietIngezetenen.lean`: art. 2.62–2.81. Inschrijving in de RNI, de gegevens van art. 2.69 en hun bronnen.
  - `H03/Verstrekking.lean`: art. 3.1–3.24. De drie routes (Onze Minister systematisch, elk college, de bijhoudingsgemeente via verordening) in `route`, de toegestane gegevens van art. 3.9 lid 4, geheimhouding (art. 3.21), kosten en de rechten van de burger.
  - `H04/Toezicht.lean`: art. 4.1–4.16a. Toezicht, oude registers, A-nummer, overgang van GBA naar BRP en experimenten.
  - `H04/Slotbepalingen.lean`: art. 4.17–4.21. Bestuurlijke boete (ten hoogste € 325), archieftermijn, intrekking en citeertitel.
- Keuzes: verwachtingen over verblijf ("gedurende een half jaar ten minste twee derde van de tijd") zijn invoer in dagen; "ten minste twee derde" is `3 · deel ≥ 2 · totaal`. De lengte van maand, drie maanden, half jaar en jaar is een parameter (`Perioden`, standaard 30, 91, 183 en 365 dagen). Open normen ("woont", "gerede twijfel", "onevenredig geschaad") zijn invoer.
- Samenhang: [Algemene wet bestuursrecht](../AlgemeneWetBestuursrecht/README.md) (art. 2.60, 3.18, 3.24: besluit), [AVG](../AVG/README.md) (art. 2.54, 2.55, 2.58, 2.58a, 3.20a), [Gemeentewet](../Gemeentewet/README.md) (art. 4.1 lid 2: art. 124 en 268 buiten toepassing; `Gemeentewet.Orgaan` in `Orgaan.gemeente`), [Vreemdelingenwet 2000](../Vreemdelingenwet2000/README.md) (art. 2.9 lid 2 onder c, 2.31), [Burgerlijk Wetboek](../BurgerlijkWetboek/README.md) (art. 2.8 lid 2 onder c, 2.25, 2.27 lid 4, 2.32), [Wet op de identificatieplicht](../WetOpDeIdentificatieplicht/README.md) (art. 2.52, 2.80). Die verwijzingen zijn alleen als artikelnummer vastgelegd.

### Bevindingen

- [ ] Art. 1.1 onder o, 1°: bij een gelijk aantal overnachtingen op twee woonadressen bepaalt de wet niet welk adres het woonadres is (`art1_1_o_gelijkeStand`).
- [ ] Art. 1.1 onder t en u: een publiekrechtelijke rechtspersoon zelf is geen overheidsorgaan (geen orgaan) en geen derde (`art1_1_publiekrechtelijkeRechtspersoonNergens`).
- [ ] Art. 2.7 lid 3 noemt alleen art. 2.57 als grond om een algemeen gegeven te verwijderen, maar art. 2.56a lid 4 verwijdert ook gegevens over een levenloos geboren kind (`art2_7_lid3_overledenKind`).
- [ ] Art. 2.8a lid 2 verwijst naar "een geschrift als bedoeld onder d", maar onderdeel d beschrijft alleen een verklaring (`art2_8a_lid2_verklaringAlsLaatste`).
- [ ] Art. 2.19 lid 4: ook bij tijdige aangifte geldt de ontvangstdatum, niet de aanvang van het verblijf; bij adreswijziging telt wel de opgegeven datum (`art2_19_ontvangstdatum`).
- [ ] Art. 2.4 en 2.21: wie al ingezetene is, blijft dat bij een verblijfspatroon dat voor inschrijving te kort was; de drempels zijn niet symmetrisch (`art2_21_art2_4_asymmetrie`).
- [ ] Art. 2.37a lid 3 verbiedt discriminatoire selectie alleen bij nationaliteit, geboorteplaats en afgeleide gegevens (`art2_37a_lid3_alleenGenoemdeGegevens`).
- [ ] Art. 2.43 lid 1: "voor zijn vertrek" laat open of aangifte op de vertrekdag zelf nog kan (`art2_43_venster`).
- [ ] Art. 2.58 lid 3: verlenging "met telkens acht weken" kent geen maximum, anders dan art. 12 lid 3 AVG (twee maanden) (`art2_58_onbegrensd`).
- [ ] Art. 2.60 onder f: een aantekening "in onderzoek" is geen gelijkgesteld besluit, terwijl zij de gebruiksplicht van art. 1.7 opheft (`art2_60_f_geenOnderzoek`).
- [ ] Art. 2.68: inschrijving in de RNI op verzoek van een bestuursorgaan vereist geen verschijning in persoon, op eigen verzoek wel (`art2_68_zonderVerschijning`).
- [ ] Art. 2.81 lid 3 verklaart art. 2.56a lid 4 van overeenkomstige toepassing op niet-ingezetenen, terwijl art. 2.69 die gegevens niet kent (`art2_81_lid3_2_56a`).
- [ ] Art. 3.21 lid 1 onder b: bij geheimhouding verstrekt de bijhoudingsgemeente op grond van art. 3.9 ook niet met toestemming van de ingeschrevene (`art3_21_toestemmingBijGeheimhouding`).
- [ ] Art. 3.12 lid 4 eist een kostenregeling, art. 3.17 lid 3 maakt verstrekking op grond van art. 3.12 kosteloos (`art3_12_art3_17_spanning`).
- [ ] Art. 4.5 lid 4 verklaart art. 4.4 lid 3 (beperking van wat mag worden verstrekt) niet van toepassing op het schakelregister (`art4_5_schakelregisterZonderLid3`).
- [ ] Art. 4.9 lid 1 en 2 verwijzen naar "hoofdstuk 1, afdeling 1 (2), paragraaf 2"; hoofdstuk 1 heeft geen afdelingen, bedoeld is hoofdstuk 2 (`art4_9_verwijzing`).
- [ ] Art. 4.16a lid 5: een experiment kan bij een aanhangig wetsvoorstel onbeperkt worden verlengd (`art4_16a_vierJaar`).
- [ ] Art. 4.17: overtreding van art. 2.80 (identiteitsdocument voor Onze Minister) is niet beboetbaar (`art4_17_art2_80_nietBeboetbaar`).
- [ ] Art. 4.18: voor wie op zijn honderdste ingezetene is en daarna in het buitenland overlijdt, begint de archieftermijn nooit (`art4_18_emigrantNa100`).

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

[Wet BRP op de peildatum](https://wetten.overheid.nl/BWBR0033715/2024-02-09)

- [x] APV Toelichting 3:8a → art. 1.1 (woonadres) en art. 2.7 (opgenomen gegevens). Het adres in de basisregistratie is het woonadres of een briefadres (art. 1.1 onder q, `art1_1_q_adres`); het woonadres volgt uit de verwachte overnachtingen (onder o, `art1_1_o_woonadres`). Inschrijving is dus een aanwijzing voor bewoning, geen bewijs (`art1_1_q_adresNietAltijdWoonadres`). Het adres is een algemeen gegeven (art. 2.7 lid 1 onder a, 7°).
- [ ] Koppel de APV (`ApvNissewaard/H3`) aan `art1_1_o_woonadres` en `art1_1_q_adres` waar de toelichting bij 3:8a inschrijving als aanwijzing voor bewoning gebruikt.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:37b lid 4 b → `Art2_37b_EigenWoning.ingeschreven`.
