# Besluit uitvoering Wet arbeid vreemdelingen 2022

BWBR0046078, toestand van 2027-01-01, [brontekst](https://wetten.overheid.nl/BWBR0046078/2027-01-01).

Wie mag er zonder tewerkstellingsvergunning werken, en wie krijgt een document waarop staat dat arbeid vrij is?

## Uitgewerkt

- [H02/Kennismigrant.lean](H02/Kennismigrant.lean): kennismigrant (art. 2.1 lid 1 onder a, 2, 4 en 6), Europese blauwe kaart (art. 2.2 lid 1 en 6), startende onderneming (art. 2.7 met de einddatum van
  art. 13.3) en aangewezen groepen (art. 7.10). Hier staan ook de feiten voor alle categorieën.
- [H06/Asiel.lean](H06/Asiel.lean): art. 6.1 en 6.5 en `vrijgesteldeCategorie`, alle vrijstellingen samen.
- [H06/AsielzoekerMetVergunning.lean](H06/AsielzoekerMetVergunning.lean): art. 6.2, werken tijdens een lange asielprocedure, naast art. 8 van de [Wet arbeid vreemdelingen](../WetArbeidVreemdelingen/README.md).
- [H07/Aantekening.lean](H07/Aantekening.lean): art. 7.1–7.7, de aantekening van vrije arbeid.
- [H08/Weigering.lean](H08/Weigering.lean): art. 8.1, seksuele handelingen.

## Bedragen per maand

| Categorie | 2026 | 2027 |
|---|---:|---:|
| kennismigrant van dertig of ouder of gewone blauwe kaart | € 5.942 | € 6.168 |
| kennismigrant onder de dertig | € 4.357 | € 4.523 |
| verlaagd criterium Europese blauwe kaart | € 4.754 | € 4.935 |
| kennismigrant die aan het zoekjaarcriterium voldoet of startende onderneming | € 3.122 | € 3.241 |

De maandbedragen zijn exclusief vakantiebijslag en volgen de publicaties voor
[2026](https://zoek.officielebekendmakingen.nl/stcrt-2025-43553.html) en
[2027](https://zoek.officielebekendmakingen.nl/stcrt-2026-43045.html).
De verlaagde blauwekaartgrens is zelfstandig geïndexeerd en in 2027 één euro hoger dan
vier vijfde van de gewone grens, afgerond op de dichtstbijzijnde euro.

Bij een eerste aanvraag of verlenging is volgens de [IND](https://ind.nl/nl/inkomenseisen-normbedragen)
de aanvraagdatum de loonpeildag. Bij een werkgeverswissel geldt de begindatum van het nieuwe
dienstverband. Die peildag en de toepasselijke leeftijdscategorie zijn invoer. Zonder opgegeven
loonpeildag gebruikt het model de beoordeelde dag. Voor een startupbaan telt de beoordeelde dag.

## Overgangsrecht

- **Vermogende vreemdelingen** krijgen sinds 17 april 2024 geen aantekening meer, maar wie de vergunning eerder kreeg of aanvroeg houdt haar, ook na verlenging (Stb. 2024, 83, art. IV; `art7_6_vermogendeVreemdeling`).
- **De proef met startende ondernemingen** eindigt op 1 juni 2028. Wie er dan al werkt, heeft tot en met 31 mei 2029, en zijn gezin ook (art. 13.3, Stb. 2026, 114).
- De andere wijzigingen (Stb. 2025, 87 en 131, Stb. 2026, 178) hebben geen overgangsrecht. Alle artikelen van deze toestand gelden al.

## Interpretatiekeuzes

- Bij de blauwe kaart blijft het lage bedrag na een vroege verlenging alleen gelden voor wie het al had ("blijft … van toepassing", art. 2.2 lid 6).

## Niet uitgewerkt

- Invoer: stickers van art. 6.3–6.4, art. 7.8–7.9 en de overige categorieën van hoofdstukken 2–5 (`andereCategorie`), waaronder kort verblijf met een blauwe kaart uit een andere lidstaat (art. 2.2 lid 3–5) en de
  gewijzigde art. 3.1, 3.2 en 4.5.
- Art. 8.2 (Noord-Koreaanse nationaliteit) en de jaarlijkse aanpassing van de bedragen aan de cao-lonen.
- Van de [Regeling uitvoering Wav 2022](../RegelingUitvoeringWav2022/README.md) is alleen gelezen welke groepen zij op grond van art. 7.10 aanwijst: gezinsleden van Britse grenswachters en Britse beoefenaars van een
  vrij beroep. De voorwaarden zijn invoer.
