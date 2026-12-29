# Meewerken

Hier staat hoe je meewerkt. Waarom het zo gaat, en wanneer je een nieuwe keuze vastlegt, staat in
[docs/adr/](docs/adr/README.md).

## Een artikel uitwerken

1. Kies iets uit `lake exe wetgeving volgende`, of een artikel dat je zelf nodig hebt.
2. Bestaat de regeling nog niet? Maak de map en haal de artikelnummers op:

   ```sh
   lake exe wetgeving nieuw Rijk/Paspoortwet "Paspoortwet" BWBR0005212
   python3 -I tools/bron_bwb.py Paspoortwet
   ```

   De mapnaam is de sleutel van de regeling. Zij is uniek en begint met een hoofdletter.
3. Lees het artikel in de officiële tekst, in de versie die nu geldt.
4. Verwijst het artikel naar een andere regeling? Schrijf die verwijzing eerst op met `vereist` en koppel
   haar zodra de andere bepaling er is.
5. Zet de regels in `H<hoofdstuk>/<Onderwerp>.lean` en werk de importlijsten bij: `lake exe wetgeving sync`.
6. Beschrijf in de README van de regeling wat je hebt uitgewerkt, welke lezing je koos en wat ontbreekt.
7. Controleer alles:

   ```sh
   lake build
   lake exe wetgeving kwaliteit --bijwerk
   lake exe wetgeving controleer
   ```

   `kwaliteit.txt` bewaart hoeveel regels los staan. Dat getal mag niet slechter worden;
   `lake exe wetgeving verbeter <regeling>` laat zien wat er beter kan.
   `vermeldingen` en `zonder-label` zoeken verbanden en artikellabels die nog ontbreken.

Een artikel is pas af als zijn regels meedoen: een andere regel gebruikt ze, of een benoemde stelling zegt er iets
over. [AGENTS.md](AGENTS.md) zegt wat daarvoor nodig is; dat geldt ook voor mensen.

## Een regeling bijwerken

De wet verandert; [ACTUEEL.md](ACTUEEL.md) zegt wat er te doen is. Bewerk dat bestand niet zelf, het script schrijft het:

```sh
python3 -I tools/actualiteit.py --bijwerk
```

Dat gebeurt ook elke maandag vanzelf op GitHub, met een commit op `main`.

Zijn de artikelen waarover wij regels hebben niet veranderd, dan neemt het script de nieuwe versie zelf over. Zo niet:

1. Vergelijk de oude en de nieuwe tekst van elk genoemd artikel en pas de regels aan. Bewijzen die dan mislukken, wijzen de rest aan.
2. Rekent een uitspraak of het overgangsrecht nog met de oude regel, bewaar haar dan in een eigen bestand met het jaar in de naam.
3. Haal de nieuwe artikelnummers op: `python3 -I tools/bron_bwb.py --datum <vandaag> <Sleutel>`.
4. Zet pas daarna `toestand` (rijk) of `bron` (gemeente, EU) in `Regeling.lean` op de nieuwe versie. Dat betekent: alles is nagekeken.

Een artikel onder "nieuw in de tekst, nog niet in werking" geldt nog niet. Werk je het toch uit, laat de regel dat dan zeggen, met de
ingangsdatum als die vaststaat; voorbeeld: [Etias.lean](Wetgeving/Rijk/Vreemdelingenwet2000/H01b/Etias.lean).

Verander je het script, draai dan na `lake build` ook `python3 -I tools/test_actualiteit.py`. Die toets legt de labels die het script leest
naast de labels die Lean kent (`lake exe wetgeving labels`).

Een vervallen regeling krijgt van het script `vervallen := some "…"` en blijft staan. Kijk of een geldende regeling er nog op steunt en
of er een opvolger is; die staat vaak onder "Nieuwe wetten".

In Lean staan drie datums in `Basis/Looptijd.lean`. `peildatum` is nu: zet haar af en toe op vandaag, en een bewijs over een verlopen
besluit mislukt vanzelf. `voorbeelddag` is de vaste dag voor voorbeelden. `onderzoeksdatum` is de dag waarvoor naar uitvoeringsbesluiten
bij de APV is gezocht. Staat in een oudere tekst "de peildatum" zonder meer, dan is dat 9 februari 2024.

## Link naar het Staatsblad

Elke wet en elke algemene maatregel van bestuur noemt in `Regeling.lean` het nummer waarin zij voor het eerst is bekendgemaakt, met
een link. `controleer` weigert een regeling zonder.

```lean
staatsblad := [{ jaar := 1992, nummer := "96", link := some "https://zoek.officielebekendmakingen.nl/stb-1992-96.html" }]
```

- Het nummer staat in de wetstechnische informatie van het Basiswettenbestand, onder "nieuwe-regeling":
  `https://repository.officiele-overheidspublicaties.nl/bwb/<BWBR-nummer>/<BWBR-nummer>.WTI`. Kijk of de link werkt; de controle doet dat niet.
- Staat het nummer niet bij Officiële Bekendmakingen, link dan naar de bladzijde in de scan van de Koninklijke Bibliotheek
  (`https://resolver.kb.nl/resolve?urn=…`), te vinden via Delpher.
- Is het nergens online, zet de regeling dan in `staatsbladNietOnline` in `tools/Kaart.lean` ([ADR 0026](docs/adr/0026-link-naar-het-staatsblad.md)).

## Afspraken voor de code

1. **Namen volgen het artikel**: `art2_29_lid1_inrichtingGesloten` hoort bij art. 2:29 lid 1. Zet er
   `@[artikel "2:29" 1]` boven, met het nummer zoals de officiële tekst het schrijft.
2. **Elke definitie noemt haar bron** in de docstring: artikel, lid en waar het erop aankomt de woorden zelf.
3. **Open normen worden invoer.** "In het belang van de openbare orde" is een oordeel van een
   bestuursorgaan of rechter. Leg de structuur vast, niet het oordeel.
4. **Geen nagebootste afhankelijkheden.** Beslist een andere regeling of een ander artikel, reken dan met
   dat artikel. Invoer is alleen een feit, een open norm of een besluit dat niet is gevonden. Kan het nog
   niet, schrijf dan `vereist`.
5. **Interpretatiekeuzes** staan op één plek, met de andere lezing erbij.
6. **Geen `sorry`, geen `axiom` en geen `native_decide`.**
7. **Een hogere regeling steunt niet op een gemeentelijke.** Wat een wet voor één verordening betekent, staat
   bij die verordening, zoals in `Samenloop/` van de APV Nissewaard.
8. **Een regeling steunt niet op een uitspraak.** Uitspraken staan in `Rechtspraak/` en gebruiken de wet, niet andersom.
   Zie [Rechtspraak/README.md](Rechtspraak/README.md) voor de werkwijze.
9. **Een besluit dat geen regels stelt**, zoals de instelling van een ministerie, staat niet in `Wetgeving/` maar in
   [Bekendmakingen/](Bekendmakingen/README.md), onder het blad waarin het staat.
10. **Verbanden tussen regelingen** staan in `Samenhang/` van de regeling die op de andere steunt, meestal de
   lagere. Een stelling over twee regelingen noemt de definities van allebei.

## `vereist`

```lean
vereist Alcoholwet art "3" lid 1 voor mijnRegel omdat "vergunningplicht"
vereist Alcoholbesluit voor mijnRegel omdat "verdere eisen aan leidinggevenden"
```

`art` en `lid` mogen weg als het om de hele regeling gaat. De andere regeling hoeft niet te worden
geïmporteerd, maar haar map moet wel bestaan; `lake exe wetgeving controleer` kijkt daar naar, en ook of het
artikel bestaat. Wat Lean al ziet, omdat je definitie een definitie uit een andere regeling gebruikt, hoef je
niet op te schrijven. Een `vereist` is gekoppeld als de regel met de andere bepaling rekent, of als een benoemde
stelling in haar uitspraak zowel de regel als de andere bepaling noemt. In het eerste geval mag de `vereist`-regel weg;
bij een stelling blijft hij staan.

## Scenario's

Een scenario volgt een verzonnen geval door de wet: wie, wat, wanneer, en wat komt eruit? Bedenk je een nieuw scenario, zet
het dan in `Scenarios/` van de regeling waar de vraag over gaat, ook als het door meer wetten loopt.

- **Eén bestand, één scenario.** De bestandsnaam zegt wat er gebeurt: `Scenarios/VeroordeeldeWilInDeRaad.lean`.
- Bovenaan staat het verhaal in gewone taal, met de vraag en de artikelen. Daarna de feiten als definities en de
  uitkomst als stelling met de naam `uitkomst`.
- Gebruik de namespace `Wetgeving.<Regeling>.Scenarios.<Bestandsnaam>`, zodat namen niet botsen.
- Een scenario stelt geen recht vast: geen `@[artikel]`, en geen regel importeert een scenario.
- Geldt een uitkomst voor iedereen, bewijs haar dan algemeen bij de regel of in `Samenhang/`.

Een kort voorbeeld dat één regel verduidelijkt, blijft gewoon als `example` bij die regel staan.
Voorbeeld: [VeroordeeldeWilInDeRaad.lean](Wetgeving/Rijk/Gemeentewet/Scenarios/VeroordeeldeWilInDeRaad.lean).

## Verkeerde verwijzingen

Wijst de wettekst naar een verkeerd lid of een vervallen artikel, leg dan vast wat er staat en wat is bedoeld. Het liefst bij een
stelling die de fout laat zien:

```lean
@[verkeerdeVerwijzing in "6.3" lid 9, staat "6.3" lid 2, bedoeld "6.3" lid 3 en "6.3" lid 4]
theorem art6_3_lid9_verkeerdLid ...
```

Is er geen zinnige stelling over te bewijzen, zet het dan in `Verwijzingen.lean` van de regeling:

```lean
verkeerdeVerwijzing in "30a" lid 3, staat "57", bedoeld onbekend, omdat "art. 57 is vervallen"
```

- Een bepaling van een andere regeling krijgt haar sleutel ervoor: `staat Kieswet "E 13" lid 1`. Een onderdeel is `onder "b"`.
- `bedoeld onbekend`: niet te zeggen. `bedoeld geen`: de verwijzing had moeten verdwijnen.
- Klopt de verwijzing pas vanaf een latere dag niet meer, zet dan `vanaf "2027-01-01"` achter het bedoelde.
- De regel zelf rekent met de bedoelde bepaling; kies je anders, zeg dat dan in de README.

`lake exe wetgeving verwijzingen [regeling]` geeft de lijst en `controleer` weigert een bedoeld artikel dat niet bestaat.
`python3 -I tools/verwijzingen.py [Sleutel]` legt elk geval naast de officiële tekst, ook de leden en onderdelen. Wijzigt een van de
artikelen, dan staat er in ACTUEEL.md "verkeerde verwijzing, misschien hersteld". Is zij hersteld, haal haar dan weg, ook uit
`BEVINDINGEN.md`.

Tikfouten, oude namen en verwijzingen die ontbreken, horen alleen in `BEVINDINGEN.md`.

## Bevindingen

Zie je een fout of onduidelijkheid in de wettekst, zet die dan in `BEVINDINGEN.md` van die regeling, met het
artikel, wat er staat en waarom dat niet klopt. Een stelling die het laat zien, maakt een bevinding sterker.
Gaat het om twee regelingen, dan hoort zij bij de regeling die verwijst. Een verwijzing die niet klopt, leg je ook vast met `verkeerdeVerwijzing`.

## Licentie

Je bijdrage valt onder [CC0 1.0](LICENSE).
