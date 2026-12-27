# 0024. Een verkeerde verwijzing staat in Lean

- **Status:** geldt
- **Datum:** 27 december 2026
- **Wie:** idee van de beheerder, ontwerp van een agent

## Context

Wetten verwijzen geregeld naar een lid dat is opgeschoven of een artikel dat is vervallen. Dat stond als tekst in `BEVINDINGEN.md`, soms
met een stelling, elke keer in een andere vorm. De beheerder wilde zulke fouten met een programma kunnen vinden en nalopen.

Er was nog een probleem: herstelt de wetgever een fout, dan bleef zij ongemerkt in onze bevindingen staan.

## Besluit

- Elke verkeerde verwijzing krijgt `verkeerdeVerwijzing`, met de plaats, wat er staat en wat is bedoeld. Bij voorkeur als attribuut op
  een stelling die de fout laat zien; anders als commando met een reden.
- `lake exe wetgeving verwijzingen` geeft de lijst. `controleer` weigert een plaats of een bedoeld artikel dat niet bestaat.
- `tools/verwijzingen.py` legt elk geval naast de officiële tekst.
- `tools/actualiteit.py` meldt het als een van de genoemde artikelen wijzigt, ook in een andere wet, en neemt die nieuwe versie dan niet
  vanzelf over.

## Gevolgen

- `BEVINDINGEN.md` blijft de uitleg voor mensen. De twee kunnen uit elkaar lopen; geen controle vergelijkt ze.
- `bedoeld` is onze lezing, geen recht. Weten wij het niet, dan staat er `onbekend`.
- Een commando is een bewering, geen bewijs. De opdracht telt daarom apart hoeveel gevallen een stelling hebben.
- `controleer` kent alleen artikelnummers. Leden en onderdelen controleert alleen het script, met de teksten van het Basiswettenbestand;
  verordeningen en EU-regels moet je met de hand nakijken.

## Afgewezen alternatieven

- **Alleen een attribuut op een stelling.** Ruim de helft van de gevallen had geen stelling. Een stelling die alleen twee nummers
  vergelijkt, bewijst niets over de wet.
