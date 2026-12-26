# Besluit uitvoering Wet arbeid vreemdelingen 2022

BWBR0046078, toestand van 2026-08-01, [brontekst](https://wetten.overheid.nl/BWBR0046078/2026-08-01).

Wie mag er zonder tewerkstellingsvergunning werken, en wie krijgt een document waarop staat dat arbeid vrij is?

## Uitgewerkt

- [H02/Kennismigrant.lean](H02/Kennismigrant.lean): kennismigrant (art. 2.1 lid 1 onder a, 2, 4 en 6), Europese blauwe kaart (art. 2.2 lid 1 en 6), startende onderneming (art. 2.7 met de einddatum van
  art. 13.3) en aangewezen groepen (art. 7.10). Hier staan ook de feiten voor alle categorieën.
- [H06/Asiel.lean](H06/Asiel.lean): art. 6.1 en 6.5 en `vrijgesteldeCategorie`, alle vrijstellingen samen.
- [H06/AsielzoekerMetVergunning.lean](H06/AsielzoekerMetVergunning.lean): art. 6.2, werken tijdens een lange asielprocedure, naast art. 8 van de [Wet arbeid vreemdelingen](../WetArbeidVreemdelingen/README.md).
- [H07/Aantekening.lean](H07/Aantekening.lean): art. 7.1–7.7, de aantekening van vrije arbeid.
- [H08/Weigering.lean](H08/Weigering.lean): art. 8.1, seksuele handelingen.

## Bedragen per maand, vanaf 1 januari 2026

| Wie | Ten minste (zonder vakantiebijslag) |
|---|---:|
| kennismigrant van dertig of ouder; blauwe kaart | € 5.942 |
| kennismigrant onder de dertig | € 4.357 |
| blauwe kaart, hooguit drie jaar na het behalen van het diploma | € 4.754 |
| kennismigrant na een zoekjaar; startende onderneming | € 3.122 |

Zij veranderen elk jaar op 1 januari. Kijk dit bestand dan opnieuw na.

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
