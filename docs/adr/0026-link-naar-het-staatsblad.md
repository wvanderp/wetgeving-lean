# 0026. Elke wet heeft een link naar het Staatsblad

- **Status:** geldt
- **Datum:** 29 december 2026
- **Wie:** opdracht van de beheerder, uitwerking van een agent

## Context

`bron` wijst naar de geldende tekst op wetten.overheid.nl. Waar een wet officieel is bekendgemaakt, stond nergens. De beheerder wilde dat
elke wet een link naar het Staatsblad heeft en dat Lean dat controleert.

## Besluit

- `Regelingsgegevens` heeft een veld `staatsblad`: jaar, nummer en link van de eerste bekendmaking. Het Burgerlijk Wetboek heeft er meer,
  omdat elk boek apart is bekendgemaakt.
- `lake exe wetgeving controleer` eist het van de Grondwet, van wetten en van algemene maatregelen van bestuur. Een link naar Officiële
  Bekendmakingen moet bij het genoemde jaar en nummer passen.
- Oude nummers die daar niet staan, krijgen een link naar de scan van de Koninklijke Bibliotheek.

## Gevolgen

- De AOW (Stb. 1956, 281) en de Algemene wet inzake rijksbelastingen (Stb. 1959, 301) hebben een nummer maar geen link: op 29 december
  2026 was het nergens online gevonden. Zij staan in `staatsbladNietOnline`; komt er een link, dan vraagt de controle hen daar weg te halen.
- In de scan van Stb. 1930, 342 (Wegenwet) ontbreken de eerste bladzijden; de link wijst naar de eerste die er is, vanaf artikel 4.
- Het Wetboek van Burgerlijke Rechtsvordering kwam in tientallen nummers uit. Alleen het eerste staat erbij, Stb. 1828, 14.
- De controle gaat niet het internet op. Een dode link of een scan van de verkeerde bladzijde merkt zij niet.
- Wijzigingswetten staan er niet bij; die staan op wetten.overheid.nl.
