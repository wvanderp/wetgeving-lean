# Binnenvaartpolitiereglement

BWBR0003628, toestand van 2026-06-17, [brontekst](https://wetten.overheid.nl/BWBR0003628/2026-06-17).

## Uitgewerkt

- Alle hoofdstukken en bijlagen zijn uitgewerkt. De tekeningen van de bijlagen (lichten, seinen, verkeerstekens) zijn als datastructuren gemodelleerd; de patronen van bijlage 6 volgen de CEVNI-lezing van de afbeeldingen.
- Hoofdstuk 1 `H01/Begrippen.lean`: art. 1.01 onderdelen A–D (schepen, samenstellen, lichten en seinen, overige begrippen). `H01/AlgemeneBepalingen.lean`: art. 1.02–1.26 (verantwoordelijkheid, goed zeemanschap, belading, minimumleeftijd, meldplichten, bijzondere transporten, evenementen, ontheffing voor zelfvarende schepen). `H01/Scheepsbescheiden.lean`: art. 1.10, 1.10a en bijlage 13.
- Hoofdstuk 2 `H02/Kentekens.lean`: art. 2.01, 2.02 en 2.06 (LNG) en bijlage 1 (kenletters landen).
- Hoofdstuk 3 `H03/Tekens.lean` (art. 3.01–3.19, bijlagen 2–3) en `H03/StilliggendEnBijzonder.lean` (art. 3.20–3.38).
- Hoofdstuk 4 `H04/Geluidsseinen.lean` (art. 4.01–4.04, bijlage 6) en `H04/MarifoonRadarAis.lean` (art. 4.05–4.07, bijlage 4).
- Hoofdstuk 5 `H05/Verkeerstekens.lean`: art. 5.01–5.02, bijlage 7 (verkeerstekens) en bijlage 8 (betonning).
- Hoofdstuk 6 `H06/Vaarregels.lean` (art. 6.01–6.22) en `H06/KunstwerkenSlechtZicht.lean` (art. 6.23–6.33: veerponten, bruggen, stuwen, sluizen, slecht zicht).
- Hoofdstuk 7 `H07/Ligplaats.lean`: art. 7.01–7.11, met walstroom (7.06a). Welke schepen gemengd mogen afmeren (7.07 lid 4, 6.28 lid 12 en 15) staat in de [Regeling gemengd afmeren](../RegelingGemengdAfmeren/README.md).
- Hoofdstuk 8 `H08/AanvullendeBepalingen.lean`: art. 8.01–8.09 (kleine schepen, snelle motorboten, waterskiën, zwemmen, LNG bunkeren).
- Hoofdstuk 9 `H09/Rijksvaarwegen.lean`: art. 9.01–9.08 en bijlagen 9, 10, 14–18.
- Hoofdstuk 10 `H10/Zeehavens.lean`: art. 10.01–10.11, bijlagen 11 en 12.
- Hoofdstuk 11 `H11/Maas.lean` (vervallen), hoofdstuk 12 `H12/Westerschelde.lean`, hoofdstuk 13 `H13/DenHelder.lean`.

## Gewijzigd sinds 2017

Nagekeken op 26 december 2026. De vier wijzigingsbesluiten (Stb. 2024, 443; 2025, 98; 2025, 140; 2026, 143) hebben geen overgangsrecht en geen uitspraak in
`Rechtspraak/` rekent met de oude regels. Die zijn daarom vervangen.

- 1 januari 2025: regels voor schepen op LNG (2.06, 6.28 lid 18, 7.08 lid 3–5, 8.09); nieuwe symbolen (3.31, 3.32); de radarvergunning naast het radarpatent
  (4.06, 6.32); ligplaatsen (9.03, 10.10, bijlage 14 en 16). "Snel flikkerlicht" heet nu "licht dat snel flikkert".
- 16 april 2025: walstroom (7.06a, teken B.12). Art. 1.25 is "niet overgenomen".
- 1 juli 2025: gemengd afmeren en schutten (6.28 lid 11–17, 7.07). De oude uitzondering voor containerschepen met twee kegels (6.28 lid 13) is vervallen.
- 17 juni 2026: belading, uitzicht en stabiliteit (1.07); scheepsbescheiden (1.10, 1.10a, bijlage 13); ontheffing voor zelfvarende schepen (1.26).

## Niet uitgewerkt

- De eisen van ES-TRIN, het Reglement betreffende het scheepvaartpersoneel op de Rijn, het Binnenvaartbesluit en het Scheepsafvalstoffenbesluit Rijn- en
  binnenvaart staan nog niet in Lean. Een certificaat, patent of keuring volgens die regels is invoer.
- De ministeriële regels over de ontheffing voor zelfvarende schepen (1.26 lid 3) zijn niet opgezocht.
- Vergelijk het begrip schip met de dossierkwalificatie ‘vaartuig’ in 5:24–5:25 en 5:31.
