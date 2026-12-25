# Voor agents

Nederlands recht in Lean 4, zonder Mathlib. Lees eerst [CONTRIBUTING.md](CONTRIBUTING.md): de afspraken voor
de code staan daar en gelden ook hier. Tekst, namen en commits zijn in het Nederlands.

## Wanneer is het af?

Een artikel dat alleen is overgeschreven, is niet af. De waarde zit in de verbanden en de bewijzen.

1. **Elke nieuwe regel doet mee.** Een andere regel gebruikt haar, of een benoemde stelling (`theorem`) zegt er
   iets over. Een `example` telt niet mee: Lean bewaart het niet.
2. **Staat de andere bepaling al in Lean, koppel haar dan.** Reken ermee, of bewijs in `Samenhang/` hoe de twee
   zich verhouden. Lukt het bewijs niet omdat de teksten botsen, dan is dat een bevinding.
3. **Een stelling bewijst wat haar naam en docstring zeggen.** Noemt zij een andere wet, dan staat het model van
   die wet in de uitspraak zelf, niet een overgetypte versie ervan.
4. **Laat een regeling beter achter.** Herstel in elke regeling die je wijzigt ook een paar oude losse regels of
   open koppelingen; `lake exe wetgeving verbeter <regeling>` zegt welke.

`lake exe wetgeving kwaliteit` telt per regeling de losse regels en de koppelingen die al kunnen. De stand staat in
`kwaliteit.txt` en `controleer` weigert een slechtere. Is zij beter, of zijn er regels bij gekomen, leg haar dan vast met
`lake exe wetgeving kwaliteit --bijwerk`.

Een goede stelling kan mislukken: zij zou niet meer kloppen als iemand een termijn, bedrag of voorwaarde
verkeerd overneemt. Herhaal dus niet de definitie, en verzwak een stelling niet om het bewijs rond te krijgen.

## Bronnen

Schrijf nooit wettekst uit je geheugen. Haal de officiële tekst van de peildatum op (`tools/bron_bwb.py` laat
zien hoe) en zet downloads buiten de repo. Is een bron niet te vinden, zeg dat dan in de README van de regeling.

## Bouwen en controleren

- Controleer tijdens het schrijven één bestand: `lake env lean <bestand>`.
- Draai vóór elke commit `lake exe wetgeving sync`, `lake build`, `lake exe wetgeving kwaliteit --bijwerk` en
  `lake exe wetgeving controleer`.
- Heeft de machine weinig geheugen, zet dan `LEAN_NUM_THREADS=4` ervoor en draai één build tegelijk.
- Zeg in je verslag wat je niet hebt gecontroleerd of niet hebt kunnen bewijzen.
