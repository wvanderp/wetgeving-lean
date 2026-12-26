# Telecommunicatiewet

BWBR0009950, toestand van 2026-08-15, [brontekst](https://wetten.overheid.nl/BWBR0009950/2026-08-15).

## Uitgewerkt

- `H05/Kabels.lean`: de begrippen van art. 1.1 (openbaar elektronisch communicatienetwerk, kabels, openbare gronden), art. 5.1, 5.2 lid 1, 5.4 lid 1–2, 5.6, 5.15 en 5.16. "Openbare weg" is niet gedefinieerd; we volgen de [Wegenwet](../Wegenwet/README.md) (`openbareWeg`).
- `H01/Nummer.lean`: het begrip nummer uit art. 1.1.
- `H07a/Toegankelijkheid.lean`: hoofdstuk 7a (art. 7a.1–7a.5), sinds 28 juni 2025: telefoon- en internetdiensten moeten toegankelijk zijn voor mensen met een beperking. Ook het overgangsrecht voor lopende contracten (art. VIII lid 2 van Stb. 2024, 87) en het toezicht (art. 15.1).
- `H13/Medewerking.lean`: art. 13.2, 13.4 en 13.6 lid 2: wie moet meewerken aan een tap of gegevens moet geven. `Samenhang/Strafvordering.lean` legt dat naast het Wetboek van Strafvordering. Hoe het aansluit op de Wiv 2017 staat bij [die wet](../WetInlichtingenEnVeiligheidsdiensten2017/README.md).

## Interpretatiekeuzes

- "voor eenieder toegankelijk" (art. 1.1, openbare gronden onder b) betrokken op alles onder b, ook op het water zelf.
- Een oud contract mag tot en met 27 juni 2030 ongewijzigd doorlopen; "uiterlijk tot vijf jaar na die datum" kan ook de dag erna nog omvatten.
- Een bevel tot aftappen van de officier van justitie is een "bijzondere last" (art. 13.6 lid 2).

## Niet uitgewerkt

- Art. 5.2 lid 2–11, 5.3, 5.5, 5.7–5.14 (niet-openbare gronden, schadevergoeding, verplaatsing) zijn niet uitgewerkt: zij beantwoorden de vraag "voorziet de wet" voor openbare plaatsen en openbaar water niet.
- Richtlijn (EU) 2019/882 staat niet in Lean. Of een dienst aan haar toegankelijkheidsvoorschriften voldoet, is invoer. Het overgangsrecht voor oude apparatuur en zelfbedieningsterminals (art. VIII lid 1 en 3) ontbreekt.
- De andere gewijzigde artikelen: 3.10, 3.22, 6a.20, 10.15, 11.7 (telefonische verkoop), 11.13, 11a.1–11a.3 (beveiliging, deels verhuisd naar de Cyberbeveiligingswet) en 15.1 lid 1 in detail.
