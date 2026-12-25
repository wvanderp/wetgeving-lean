# Postbesluit 2009

BWBR0025577, toestand van 2026-07-01, [brontekst](https://wetten.overheid.nl/BWBR0025577/2026-07-01).

Dit besluit werkt de [Postwet 2009](../Postwet2009/README.md) uit. Sinds 1 juli 2026 mag een gewone brief er twee bezorgdagen over doen, en vanaf 1 juli 2027 drie.

## Uitgewerkt

- `H01/Poststukken.lean`: poststukken die geen brief zijn (art. 1 onder e en art. 2).
- `H02/Afmetingen.lean`: de maten (art. 4), vergeleken met art. 2 van de [Postregeling 2009](../Postregeling2009/README.md).
- `H03/Bezorging.lean`: hoe snel een brief er moet zijn (art. 4a), op de echte kalender. `art4a_postwet16` bewijst dat het aantal bezorgdagen klopt met de wet.
- `H03/Porten.lean`: betalen met postzegels en aanbieden (art. 6 lid 1 en art. 7 lid 1).

De mappen `H01` tot en met `H03` zijn de paragrafen 1 tot en met 3.

## Interpretatiekeuzes

- "Officiële feestdag" (art. 4a) is een algemeen erkende feestdag volgens art. 3 lid 1 van de [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md). Goede Vrijdag telt dus als bezorgdag. Het besluit zegt niet welke dagen het bedoelt.
- "Tot 20 kilogram" is minder dan 20 kilogram.

## Niet uitgewerkt

- De spreiding van postkantoren en brievenbussen (art. 4b–4d en 8), de inhoud van de algemene voorwaarden (art. 5 en 7 lid 2), Europese kwaliteitsnormen (art. 9), aansprakelijkheid (art. 11) en de selectieprocedure (art. 18).
