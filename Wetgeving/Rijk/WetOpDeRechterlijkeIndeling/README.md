# Wet op de rechterlijke indeling

BWBR0002080, toestand van 2027-01-01, [brontekst](https://wetten.overheid.nl/BWBR0002080/2027-01-01).

Elk artikel heeft een regel. Fouten in de tekst staan in [BEVINDINGEN.md](BEVINDINGEN.md).

## Uitgewerkt

- [`H01/Gerechten.lean`](H01/Gerechten.lean): art. 1, 2 en 14–17, de elf rechtbanken, de vier gerechtshoven en de ressorten.
- [`H01/Arrondissementen.lean`](H01/Arrondissementen.lean): art. 3–13, 18 en 19, welke gemeente in welk arrondissement ligt, herindeling en citeertitel.
  `Gemeente.arrondissement` en `Gemeente.ressort` geven bij een gemeente de rechtbank en het gerechtshof.

Bewezen is dat elke gemeente in hoogstens één arrondissement ligt (`hoogstensEenArrondissement`) en dat elke provincie buiten Noord-Holland, Zuid-Holland en
Noord-Brabant in haar geheel in één arrondissement ligt (`andereProvincies`).

## Herindeling Hilversum en Wijdemeren

Sinds 1 januari 2027 noemt art. 7 alleen Hilversum voor het samengevoegde grondgebied. Op 31 december
2026 vielen beide gemeenten nog afzonderlijk onder de rechtbank Midden-Nederland.
De historische toets voor Wijdemeren staat in `Gemeente.arrondissementOp`.
[Stb. 2026, 208](https://zoek.officielebekendmakingen.nl/stb-2026-208.html)

## Gekozen lezingen

- "Watersland" (art. 8) is de gemeente Waterland, en "Bergen" is daar de gemeente in Noord-Holland. `Rechtbank.noemt` houdt zich aan de letter.
- Of een gemeente bestaat, controleert de functie niet: in een provincie die in haar geheel is genoemd, telt elke naam.

De indeling van vóór de herindeling is vergeleken met het CBS voor 2024 (Gebieden in Nederland, tabel 85755NED). Alle 342 gemeenten komen overeen.

## Koppelingen

De [Awb](../AlgemeneWetBestuursrecht/README.md) bepaalt hiermee de bevoegde rechtbank (`art8_7_vanGemeenten`) en gebruikt de volgorde van art. 1 (art. 8:8) en de ressorten
(bijlage 2, art. 8). Ook de [Wet op de rechterlijke organisatie](../WetOpDeRechterlijkeOrganisatie/README.md) en het
[Wetboek van Strafvordering](../WetboekVanStrafvordering/README.md) rekenen ermee.

Een zaak die op de dag van een herindeling zelf begint, valt wel onder art. 18, maar niet onder art. 75 van de
[Wet algemene regels herindeling](../WetAlgemeneRegelsHerindeling/README.md); zie [`Samenhang/Herindeling.lean`](Samenhang/Herindeling.lean).
