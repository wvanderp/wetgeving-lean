# Wet kwaliteit incassodienstverlening

BWBR0046685, toestand van 2026-10-01, [brontekst](https://wetten.overheid.nl/BWBR0046685/2026-10-01). Op 29 december 2026 is dat de geldende tekst.

Wie beroepsmatig geld int bij particulieren, moet in een register staan en aan kwaliteitseisen voldoen. Een ongeregistreerd bureau hoeft de schuldenaar niet te betalen. De wet geldt sinds 1 april 2024, maar art. 18
over die schuldenaar pas sinds 1 oktober 2026. Dat was zo gepland: bestaande bureaus kregen eerst een jaar om zich te registreren, en daarna wachtte de wetgever nog achttien maanden
(`art18_achttienMaandenNaOvergang`). Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H01/Reikwijdte.lean`](H01/Reikwijdte.lean) | 1, 2 | voor welk incassowerk de wet geldt |
| [`H02/Registratie.lean`](H02/Registratie.lean) | 3–5, 8 | register, verbod, beslistermijn, wijziging |
| [`H02/Toelating.lean`](H02/Toelating.lean) | 5–7, 9, 10, 17 | buiten behandeling laten, weigeren, schorsen, doorhalen |
| [`H03/Uitvoering.lean`](H03/Uitvoering.lean) | 1, 11–13 | naam, personeel, kwaliteit |
| [`H03/Handhaving.lean`](H03/Handhaving.lean) | 14–16 | toezicht, dwangsom, boete |
| [`H03/Schuldenaar.lean`](H03/Schuldenaar.lean) | 18 | niet betalen, geen rente, geen incassokosten |
| [`H05/Samenwerking.lean`](H05/Samenwerking.lean) | 19 | meldingen en gegevens delen |
| [`H06/Kosten.lean`](H06/Kosten.lean) | 20 | wie de uitvoering betaalt |
| [`H08/Overgangsrecht.lean`](H08/Overgangsrecht.lean) | 28–30 | overgangsjaar en evaluatie |
| [`Samenhang/WetEconomischeDelicten.lean`](Samenhang/WetEconomischeDelicten.lean) | 4, 16 | werken zonder registratie is strafbaar |
| [`Scenarios/`](Scenarios) | | [een brief van een ongeregistreerd bureau](Scenarios/BriefVanOngeregistreerdBureau.lean) |

## Gekozen lezingen

- **Deurwaarders en advocaten (art. 18).** Het artikel treft alleen wie zich had moeten registreren. De letterlijke lezing staat ernaast (`Lezing18`).
- **Overgang bij art. 18.** Het artikel werkt vanaf 1 oktober 2026, ook voor een schuld die al liep. Incassowerk dat eerder begon, telt niet mee. De wet zegt hier niets over.
- **Rente (art. 18 lid 1).** Na een verzoek van een ongeregistreerd bureau gaat de rente niet opnieuw lopen, ook niet als een geregistreerd bureau het overneemt. De tekst noemt geen einde.
- **Incassokosten (art. 18 lid 2).** Kosten voor werk van vóór het eerste ongeregistreerde bureau blijven verschuldigd.
- **Vijf jaar (art. 7 lid 1 onder c en f).** Precies vijf jaar na de uitspraak of doorhaling telt zij niet meer mee.
- **Boete voor art. 13 (art. 16 lid 3 onder c).** Letterlijk gelezen: alleen voor de nadere regels, niet voor art. 13 zelf.
- **Maatregelen (art. 7 lid 1 onder b).** Alleen een maatregel die nog loopt. Voor het verleden heeft onderdeel c een eigen regel.

## Wat ontbreekt

- Het Besluit, de Regeling en de Beleidsregels kwaliteit incassodienstverlening (BWBR0049422, BWBR0049507, BWBR0049548): vakbekwaamheid, tarieven en nadere eisen. Zij staan nog niet in dit project.
- De Advocatenwet, Gerechtsdeurwaarderswet, Faillissementswet, Wet handhaving consumentenbescherming en Wet op het financieel toezicht hebben hier nog geen regels (`vereist`).
- Welke gegevens de aanvrager niet hoeft te geven omdat zij al in het handelsregister staan (art. 5 lid 1 onder c–e).
- Art. 3 lid 3 en 4 (gegevensverwerking), 9 lid 2 en 4, 10 lid 2 en 19 lid 3 en 4 hebben geen regel. Art. 21–27 wijzigen andere wetten.
- Art. 18 lid 1 noemt ook de handelsrente van art. 6:119a BW. Alleen de gewone rente is doorgerekend.
- Van de toelichting is alleen de reden voor de latere ingang van art. 18 opgezocht (Kamerstukken II 2020/21, 35 733, nr. 3 en Stb. 2024, 44). De rest en de praktijk zijn niet geraadpleegd. Of de wetgever een bevinding heeft voorzien, is dus niet bekend.
