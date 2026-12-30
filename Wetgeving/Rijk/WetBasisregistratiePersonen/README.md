# Wet basisregistratie personen

BWBR0033715, toestand van 2026-10-01, [brontekst](https://wetten.overheid.nl/BWBR0033715/2026-10-01).

## Drie groepen ingeschrevenen

Sinds 11 november 2025 (Stb. 2025, 304) staan ook de inwoners van Bonaire, Sint Eustatius en Saba in de basisregistratie.

| Groep | Afdeling van hoofdstuk 2 | Wie houdt bij | Waar komen de gegevens vandaan |
|---|---|---|---|
| ingezetene | 1 | het college | akten, aangiften en andere bronnen |
| niet-ingezetene | 2 | Onze Minister | de betrokkene of een aangewezen bestuursorgaan |
| ingezetene van een openbaar lichaam | 3 | Onze Minister | de basisadministratie van het eiland |

`art2_1_63_82_dekkend` bewijst dat de drie afdelingen samen iedere ingeschrevene dekken. Wie op een eiland woont, is geen "ingezetene" in de zin van deze wet
(`art1_1_ab_geenIngezetene`).

## Versies

Nagekeken van 1 oktober 2023 tot 1 oktober 2026. Naast Stb. 2025, 304 wijzigden Stb. 2024, 391 (12 februari 2025, alleen taal) en Stb. 2026, 180 (1 oktober 2026, gegevens voor de
identiteitskaart, art. 2.7 en 2.36) deze wet. Geen van de drie heeft overgangsrecht voor deze wet. Alle nieuwe artikelen gelden al.

## Uitgewerkt

- Alle 160 geldende artikelen. Art. 4.14 is vervallen.
  - `H01/Algemeen.lean`: art. 1.1–1.15. Begrippen (ingezetene, woonadres, adres, tijdelijk verblijfsadres, overheidsorgaan, derde), doel, verantwoordelijkheden, verplicht gebruik van authentieke gegevens (art. 1.7–1.8), kosten en overleg.
  - `H02/Inschrijving.lean`: art. 2.1–2.26. Inschrijving van ingezetenen, de gegevens van art. 2.7, de rangorde van bronnen (art. 2.8, 2.8a), datums van verblijf, adreswijziging en vertrek, briefadres en aantekeningen.
  - `H02/Mededelingen.lean`: art. 2.27–2.37g. Mededelingsplichten van overheidsorganen in één tabel, terugmelding (art. 2.34) en de ondersteuning bij adresonderzoek met het verbod op discriminatoire selectie (§ 4a).
  - `H02/Burger.lean`: art. 2.38–2.61. Aangifteplichten met termijnvensters, briefadres, wie de plichten draagt en wie ze voor een ander mag vervullen, rechten van de burger, besluiten (art. 2.60) en rechtsgang (art. 2.61).
  - `H02/NietIngezetenen.lean`: art. 2.62–2.81. Inschrijving in de RNI, de gegevens van art. 2.69 en hun bronnen.
  - `H02/OpenbareLichamen.lean`: art. 2.82–2.86. De inwoners van Bonaire, Sint Eustatius en Saba: overname uit de persoonslijst op het eiland, en hun rechten.
  - `H03/Verstrekking.lean`: art. 3.1–3.24. De drie routes (Onze Minister systematisch, elk college, de bijhoudingsgemeente via verordening) in `route`, de toegestane gegevens van art. 3.9 lid 4, geheimhouding (art. 3.21), kosten en de rechten van de burger.
  - `H04/Toezicht.lean`: art. 4.1–4.16a. Toezicht, oude registers, A-nummer, overgang van GBA naar BRP en experimenten.
  - `H04/Slotbepalingen.lean`: art. 4.17–4.21. Bestuurlijke boete (ten hoogste € 325), archieftermijn, intrekking en citeertitel.
- Samenhang: [Algemene wet bestuursrecht](../AlgemeneWetBestuursrecht/README.md) (art. 2.60, 3.18, 3.24: besluit), [AVG](../../Europa/AVG/README.md) (art. 2.54, 2.55, 2.58, 2.58a, 3.20a), [Gemeentewet](../Gemeentewet/README.md) (art. 4.1 lid 2: art. 124 en 268 buiten toepassing; `Gemeentewet.Orgaan` in `Orgaan.gemeente`), [Vreemdelingenwet 2000](../Vreemdelingenwet2000/README.md) (art. 2.9 lid 2 onder c, 2.31), [Burgerlijk Wetboek](../BurgerlijkWetboek/README.md) (art. 2.8 lid 2 onder c, 2.25, 2.27 lid 4, 2.32), [Wet op de identificatieplicht](../WetOpDeIdentificatieplicht/README.md) (art. 2.52, 2.80), [Wet basisadministraties persoonsgegevens BES](../WetBasisadministratiesPersoonsgegevensBES/README.md) (art. 2.84–2.86). In Lean gekoppeld zijn art. 2.8 lid 2 onder c (1:45 BW), 2.9 lid 2 onder c, 2.25 (1:9 BW), 2.52, 2.55 lid 1 (art. 15 AVG), 2.60, 2.80, 2.84, 2.85, 3.18 en 3.24. De andere verwijzingen zijn alleen als artikelnummer vastgelegd.

## Nagekeken

Op 31 december 2026 is de tekst van art. 1.2 tot en met 4.21 naast de regels gelegd, op de lange opsommingen na. Vijf fouten, alle hersteld:

- art. 2.35 lid 3: de plicht om inlichtingen te geven rust ook op een college, niet alleen op Onze Minister (`art2_35_overEnWeer`);
- art. 2.38 lid 5: de termijn was een dag te lang (`art2_38_lid5_vijfDagen`);
- art. 3.21 lid 3: op de laatste dag van de termijn mag nog niet worden verstrekt (`art3_21_lid3_eerstDeTermijn`);
- art. 3.22 lid 1: de twintig jaar lopen van dag tot dag, niet per kalenderjaar (`art3_22_twintigJaar`);
- art. 4.8 lid 1: na overdracht aan een gemeente zijn er geen heffingen van Onze Minister meer (`art4_8_naOverdracht`).

De dag honderd jaar na de geboorte (art. 4.18) volgt nu de kalender in plaats van 365,25 dagen per jaar.

Breekproef op dezelfde dag, op alle 428 veranderingen die het script kent: eerst bleven er 259 onopgemerkt, nu nog 8 in de regels en het jaartal van het Staatsblad. Die 8 veranderen de betekenis niet of
gaan over een losse vaststelling, zoals dat art. 4.14 is vervallen. Veel van de nieuwe stellingen staan in [`H02/Samenhang.lean`](H02/Samenhang.lean).

## Interpretatiekeuzes

- verwachtingen over verblijf ("gedurende een half jaar ten minste twee derde van de tijd") zijn invoer in dagen; "ten minste twee derde" is `3 · deel ≥ 2 · totaal`. De lengte van maand, drie maanden, half jaar en jaar is een parameter (`Perioden`, standaard 30, 91, 183 en 365 dagen). Open normen ("woont", "gerede twijfel", "onevenredig geschaad") zijn invoer.
- **De termijn van art. 2.38 lid 5.** "Vijf dagen" die aanvangen "met ingang van de dag na" de gebeurtenis, eindigen op de vijfde dag erna, net als in lid 1. Andere lezing: de aanvang van lid 1 verschuift een dag, en dan is het de zesde.
