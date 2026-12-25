# 0023. Het project volgt het recht dat nu geldt

- **Status:** geldt; de uitwerking is nog bezig
- **Datum:** 25 december 2026
- **Wie:** beheerder
- **Vervangt:** [0014](0014-vaste-peildatum-2024.md)

## Context

Alle regelingen stonden in de versie van 9 februari 2024. Bijna drie jaar later zijn veel wetten gewijzigd en sommige vervallen. De
beheerder wil dat de repo gaat over de wetten die nu gelden.

## Besluit

De peildatum is voortaan vandaag. Een script vergelijkt de repo met de officiële registers. Het markeert vervallen wetten, en zet
nieuwe wetten en wetswijzigingen op een todolijst.

## Gevolgen

- De overgang gaat per regeling. Tot een regeling is bijgewerkt, staat daar nog de tekst van de oude peildatum.
- In die tijd kunnen wetten uit verschillende jaren naast elkaar staan. Een bewijs over twee wetten kan dan over versies gaan die nooit
  tegelijk golden.
- Het recht blijft veranderen, dus bijwerken is vast werk geworden.
- Een script vindt wat er is gewijzigd. De nieuwe tekst lezen en de regel aanpassen blijft gewoon werk
  ([0013](0013-officiele-bron.md)).

## Nog open

- Wat gebeurt er met oud recht waar een uitspraak nog op steunt ([0016](0016-uitspraak-naar-recht-van-haar-datum.md))?
- Blijft een vervallen wet staan met een markering, ook als niets haar meer nodig heeft
  ([0008](0008-geen-lege-regelingen.md))?

Op het moment van schrijven stond het script nog niet op `main`. Vul deze ADR aan als de werkwijze vastligt.
