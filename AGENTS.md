# Voor agents

Nederlands recht in Lean 4, zonder Mathlib. Lees eerst [CONTRIBUTING.md](CONTRIBUTING.md): de afspraken voor
de code staan daar en gelden ook hier. Tekst, namen en commits zijn in het Nederlands.

Waarom iets zo is, staat in [docs/adr/](docs/adr/README.md). Lees daar de betreffende ADR voordat je een afspraak verandert, en
schrijf een nieuwe bij een keuze die voor meer dan één regeling geldt.

## Wanneer is het af?

Een artikel dat alleen is overgeschreven, is niet af. De waarde zit in de verbanden en de bewijzen.

1. **Elke nieuwe regel doet mee.** Een andere regel gebruikt haar, of een benoemde stelling (`theorem`) zegt er
   iets over. Een `example` telt niet mee: Lean bewaart het niet.
2. **Staat de andere bepaling al in Lean, koppel haar dan.** Reken ermee, of bewijs in `Samenhang/` hoe de twee
   zich verhouden. Lukt het bewijs niet omdat de teksten botsen, dan is dat een bevinding.
   Een verwijzing in de wettekst die niet klopt, krijgt `verkeerdeVerwijzing`; zie [CONTRIBUTING.md](CONTRIBUTING.md).
3. **Een stelling bewijst wat haar naam en docstring zeggen.** Noemt zij een andere wet, dan staat het model van
   die wet in de uitspraak zelf, niet een overgetypte versie ervan.
4. **Laat een regeling beter achter.** Herstel in elke regeling die je wijzigt ook een paar oude losse regels of
   open koppelingen; `lake exe wetgeving verbeter <regeling>` zegt welke.

`lake exe wetgeving kwaliteit` telt per regeling de losse regels en de koppelingen die al kunnen. De stand staat in
`kwaliteit.txt` en `controleer` weigert een slechtere. Is zij beter, of zijn er regels bij gekomen, leg haar dan vast met
`lake exe wetgeving kwaliteit --bijwerk`.

Een nieuw scenario krijgt een eigen bestand in `Scenarios/` van de regeling, zie [CONTRIBUTING.md](CONTRIBUTING.md). Korte
voorbeelden bij een regel blijven daar staan; verplaats of verwijder ze niet.

Een goede stelling kan mislukken: zij zou niet meer kloppen als iemand een termijn, bedrag of voorwaarde
verkeerd overneemt. Herhaal dus niet de definitie, en verzwak een stelling niet om het bewijs rond te krijgen.

## Soorten beurten

Een beurt is één opdracht voor één agent. Begin met `python3 -I tools/actualiteit.py --bijwerk` en commit het resultaat. Wissel de
beurten in deze volgorde af, zodat er niet alleen artikelen bij komen.

0. **Bijwerken.** Neem uit [ACTUEEL.md](ACTUEEL.md) één gewijzigde of vervallen regeling, bij voorkeur een waar veel andere op
   steunen, en volg "Een regeling bijwerken" in [CONTRIBUTING.md](CONTRIBUTING.md). Klaar: zij staat niet meer in de lijst. Zolang er
   gewijzigde regelingen in de lijst staan, is elke tweede beurt deze.

1. **Koppelen.** Neem tien punten onder "koppel" uit `lake exe wetgeving verbeter`, liefst tussen dezelfde twee regelingen.
   Lees van beide bepalingen de officiële tekst. Reken met de andere bepaling, of bewijs in `Samenhang/` hoe de twee zich
   verhouden. Klaar: elk punt is gekoppeld of staat als bevinding in `BEVINDINGEN.md`. Blijkt een `vereist` onterecht, haal
   hem dan weg en zeg waarom in de commit.
2. **Nakijken.** Kies een regeling die jij niet hebt geschreven en trek twintig artikelen die al een regel hebben, met `shuf`
   en niet op gevoel. Leg elk lid naast de officiële tekst: voorwaarden, uitzonderingen, getallen, en/of, tot of tot en met.
   Klaar: fouten zijn hersteld, met een stelling die de fout had gevangen. Zet in de README van de regeling onder
   "Nagekeken" de datum, de getrokken artikelen en het aantal fouten, ook als dat nul is.
3. **Breken.** Trek met `shuf` twintig regels uit een regeling. Verander in elk één ding: een getal, een teken, een
   voorwaarde. Bouw dan de modules die ervan afhangen en zet de regel terug. Klaar: elke verandering die de betekenis raakt,
   laat een bewijs mislukken, zo nodig door een nieuwe stelling. Bouw daarna alles opnieuw en commit nooit een kapotte regel; `git diff` toont aan het
   eind alleen nieuwe stellingen.
4. **Uitwerken.** Een nieuwe regeling, ook een uit "Nieuwe wetten" in ACTUEEL.md, of een deel van een grote, volgens [CONTRIBUTING.md](CONTRIBUTING.md) en de eisen
   hierboven.

## Bronnen

Schrijf nooit wettekst uit je geheugen. Haal de officiële tekst op die nu geldt (`tools/bron_bwb.py` laat
zien hoe) en zet downloads buiten de repo. Is een bron niet te vinden, zeg dat dan in de README van de regeling.

## Zuinig lezen

Alles wat je leest, gaat bij elke volgende aanroep opnieuw mee. Lees dus geen heel Lean-bestand om één regel te hergebruiken en
schrijf geen eigen script om wettekst te tonen:

- `python3 -I tools/lees.py kaart <bestand of map>`: welke definities en stellingen er zijn, zonder bewijzen.
- `python3 -I tools/lees.py regel <naam of artikel>`: de volledige tekst van die regel. Lees haar altijd voordat je ermee rekent.
- `python3 -I tools/lees.py wet <xml> <van> [<tot>]`: de officiële tekst per lid. Neem één afdeling tegelijk, niet een hele titel.

## Bouwen en controleren

- Controleer tijdens het schrijven één bestand: `lake env lean <bestand>`.
- Draai vóór elke commit `lake exe wetgeving sync`, `lake build`, `lake exe wetgeving kwaliteit --bijwerk` en
  `lake exe wetgeving controleer`.
- Heeft de machine weinig geheugen, zet dan `LEAN_NUM_THREADS=4` ervoor en draai één build tegelijk.
- Is het werk af en slagen de controles, commit dan op `main` en push naar GitHub, zonder erom te vragen
  ([ADR 0017](docs/adr/0017-alles-naar-main.md)). Push nooit met `--force`.
- Zeg in je verslag wat je niet hebt gecontroleerd of niet hebt kunnen bewijzen.
