# 0023. Het project volgt het recht dat nu geldt

- **Status:** geldt
- **Datum:** 25 december 2026
- **Wie:** beheerder; de uitwerking is van een agent
- **Vervangt:** [0014](0014-vaste-peildatum-2024.md)

## Context

Alle regelingen stonden in de versie van 9 februari 2024. Bijna drie jaar later zijn veel wetten gewijzigd en sommige vervallen. De
beheerder wil dat de repo gaat over de wetten die nu gelden.

## Besluit

De peildatum is voortaan vandaag. Een script vergelijkt de repo met de officiële registers. Het markeert vervallen wetten, en zet
nieuwe wetten en wetswijzigingen op een todolijst.

## Uitwerking

- `tools/actualiteit.py` vergelijkt per regeling de gelezen versie met het Basiswettenbestand, CVDR of EUR-Lex en schrijft
  [ACTUEEL.md](../../ACTUEEL.md). Met `--bijwerk` neemt het een nieuwe versie zelf over als geen artikel waarover een regel gaat, anders
  luidt.
- Elke maandag draait GitHub het script (`.github/workflows/actualiteit.yml`) en zet het resultaat als commit op `main`, maar alleen
  als de build en `controleer` slagen. De beheerder koos voor een commit zonder tussenstap.
- `toestand` in `Regeling.lean` is de versie die is nagekeken, `vervallen` de eerste dag waarop de regeling niet meer gold.
- Een vervallen regeling blijft staan met die markering, want oude gevallen en verwijzingen steunen erop.
- Verandert een regel waar een uitspraak nog op steunt, dan blijft de oude versie in een eigen bestand met het jaar in de naam.
- `peildatum` in Lean is een vaste datum die iemand verzet. Zou zij vanzelf meelopen, dan kon een bewijs zonder wijziging breken.
  Voorbeelden rekenen met `voorbeelddag` en schuiven dus niet mee.

## Gevolgen

- De overgang gaat per regeling. Tot een regeling is bijgewerkt, staat daar nog de tekst van de oude peildatum.
- In die tijd kunnen wetten uit verschillende jaren naast elkaar staan. Een bewijs over twee wetten kan dan over versies gaan die nooit
  tegelijk golden.
- Het recht blijft veranderen, dus bijwerken is vast werk geworden.
- Een script vindt wat er is gewijzigd. De nieuwe tekst lezen en de regel aanpassen blijft gewoon werk
  ([0013](0013-officiele-bron.md)).
- Het Basiswettenbestand toont een nieuwe versie pas rond de ingangsdatum. Wat eraan komt, vindt het script daar niet.
