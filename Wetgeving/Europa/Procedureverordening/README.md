# Verordening (EU) 2024/1348 (Procedureverordening)

CELEX:32024R1348, [geconsolideerde tekst van 27 februari 2026](https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02024R1348-20260227).

De verordening geldt sinds 12 juni 2026 voor elk asielverzoek van die dag of later. Zij vervangt de
[Procedurerichtlijn](../Procedurerichtlijn/README.md). In Nederland komt art. 35 in de plaats van de beslistermijn van art. 42
[Vreemdelingenwet 2000](../../Rijk/Vreemdelingenwet2000/README.md), dat die dag is vervallen.

## Uitgewerkt

- Art. 4 lid 2 (wie een verzoek moet kunnen ontvangen) in `H01/Autoriteiten.lean`.
- Art. 10 en 56 (blijven tot er is beslist) in `H02/RechtOmTeBlijven.lean`.
- Art. 38 (niet-ontvankelijk) en 42 (versneld) in `H03/Afdoening.lean`, art. 35 (hoe lang de behandeling mag duren) in `H03/Duur.lean` en
  art. 62 lid 1 bis en 64 (veilige landen) in `H03/VeiligLand.lean`.
- Art. 67 lid 1 en 7 (beroep en beroepstermijn) en 68 (blijven tijdens het beroep) in `H05/Beroep.lean`.
- Art. 73 (termijnen) in `H06/Termijnen.lean` en art. 78 en 79 (vanaf wanneer) in `H06/Toepassing.lean`.
- De vergelijking met de richtlijn in `Samenhang/Procedurerichtlijn.lean`: de langste termijn gaat van achttien naar twaalf maanden
  (`verlenging_korter`), de grens van 21 maanden blijft (`grens21_gebleven`).

## Wijzigingen tot 27 februari 2026

- Verordening (EU) 2026/463 (veilig derde land): art. 59 en 68 lid 3 onder b. Wie naar een veilig derde land moet of al bescherming heeft in
  een andere lidstaat, mag het beroep niet meer vanzelf hier afwachten.
- Verordening (EU) 2026/464 (veilig land van herkomst): art. 62–64, bijlage II en art. 79 lid 2, tweede alinea.
- Rectificaties van 25 november 2025 en 4 maart 2026. Art. 35 lid 6 verwijst nu naar art. 28 lid 2.

## Interpretatiekeuzes

- Feestdagen (art. 73 onder c) zijn die van art. 3 lid 1 Algemene termijnenwet, zonder de dagen die daarmee alleen zijn gelijkgesteld.
- `art67_lid7_toegestaan` rekent in hele weken, zoals de Vreemdelingenwet 2000. Vier weken passen in elke maand.

## Niet uitgewerkt

- Alle andere artikelen. Of een grond van art. 38 of 42 zich voordoet, is invoer.
- Art. 79 lid 3, tweede alinea: een lidstaat kon twee gronden voor versnelling al eerder toepassen.
