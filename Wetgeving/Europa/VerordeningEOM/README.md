# Verordening (EU) 2017/1939, instelling van het Europees Openbaar Ministerie

CELEX:32017R1939, geconsolideerde tekst van 10 januari 2021, [brontekst](https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R1939-20210110).

## Uitgewerkt

- Art. 4, 22 en 25 lid 2 in `H04/Bevoegdheid.lean`: voor welke strafbare feiten het Europees Openbaar Ministerie (EOM) optreedt. Btw-fraude telt pas vanaf twee lidstaten en tien miljoen euro.
- Art. 13 lid 1 en 2, 16 lid 1–3 en 17 lid 1 en 2 in `H03/Aanklagers.lean`: de aanklagers, hun voordracht en hun ambtstermijn.
- Art. 27 lid 1 en 28 lid 4 (met 12 lid 1) in `H05/Onderzoek.lean`: een zaak overnemen van de nationale autoriteiten, en een Europese aanklager die het onderzoek zelf doet.
- De [Wet op de rechterlijke organisatie](../../Rijk/WetOpDeRechterlijkeOrganisatie/README.md) (hoofdstuk 4a) en het [Wetboek van Strafvordering](../../Rijk/WetboekVanStrafvordering/README.md) (art. 2) rekenen ermee in hun `Samenhang/Eom.lean`.

## Wat er veranderde

Alleen een bijlage over persoonsgegevens (Gedelegeerde Verordening (EU) 2020/2153) en een rectificatie van art. 16 lid 3: de termijn kan niet worden "vernieuwd", in plaats van "verlengd". Daarmee verviel de tegenspraak met de zin erna, die een verlenging van drie jaar toestaat.

## Niet uitgewerkt

- De verdeling van zaken met de nationale autoriteiten (art. 25 lid 3–6) en de plaats en de dader van het feit (art. 23).
- Vanaf welke dag feiten meetellen (art. 120 lid 2), ook voor Nederland, dat later toetrad.
- De permanente kamers, de hoofdaanklager, onderzoeksmaatregelen, vervolging, waarborgen, gegevensbescherming, begroting en personeel. Richtlijn (EU) 2017/1371, die de feiten omschrijft, staat niet in Lean.
