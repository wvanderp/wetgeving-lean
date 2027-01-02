# Nederlandse wetgeving in Lean

Dit project legt het Nederlandse recht vast in [Lean 4](https://lean-lang.org): wetten, besluiten en
verordeningen als definities waarmee je kunt rekenen en waarover je stellingen kunt bewijzen. Het
einddoel is de hele Nederlandse wetgeving, met alle verwijzingen ertussen.

Dat levert drie dingen op:

* **Eén betekenis.** Een regel in Lean zegt precies wanneer hij geldt. Waar de tekst meer lezingen
  toelaat, staat de gekozen lezing erbij.
* **Bewijzen.** Bijvoorbeeld dat twee leden hetzelfde zeggen, dat een uitzondering nooit van
  toepassing is of dat een termijn niet langer kan duren dan de wet toelaat.
* **Fouten in de tekst.** Verwijzingen naar vervallen artikelen, gaten en tegenspraken komen vanzelf
  boven. Zij staan in een `BEVINDINGEN.md` bij de regeling.

## Stand

Dit is een begin. De Algemene plaatselijke verordening (APV) van Nissewaard is als eerste regeling
helemaal uitgewerkt, net als de Wet op de economische delicten, die van ruim honderd andere wetten bepaalt welke
straf op overtreding staat. Van de Algemene wet bestuursrecht,
de Grondwet, de Gemeentewet, het Wetboek van Strafrecht, het Wetboek van Strafvordering, de Wet op de rechterlijke
organisatie, de Wet op de rechterlijke indeling en Boek 1 en 3 van het Burgerlijk Wetboek (personen- en familierecht en
het algemene vermogensrecht) en de Wet op de inlichtingen- en veiligheidsdiensten 2017 heeft elk artikel met een norm een regel. Ook van de Wet basisregistratie personen, de Wet open overheid en de Zondagswet
staat bijna alles in Lean. De andere regelingen, ruim honderd, staan er alleen in voor zover een ander artikel ze nodig had.
Van sommige wetten is dat één artikel. `lake exe wetgeving dekking` geeft per
regeling het aantal artikelen, `lake exe wetgeving volgende` wat nog ontbreekt.

Het gaat om het recht dat nu geldt. De regelingen zijn begonnen in de versie van 9 februari 2024 en worden stuk voor stuk
bijgewerkt. [ACTUEEL.md](ACTUEEL.md) is de todolijst: welke regelingen zijn gewijzigd of vervallen en welke wetten nieuw zijn.
`python3 -I tools/actualiteit.py --bijwerk` vergelijkt alles opnieuw met de officiële registers. Een vervallen regeling blijft staan,
met `vervallen` in haar `Regeling.lean`. Een uitspraak wordt getoetst aan het recht van haar eigen datum.

> **Geen juridisch advies.** De code is grotendeels met AI geschreven en niet door juristen
> gecontroleerd. Lean controleert of de bewijzen kloppen, niet of een definitie de wet goed weergeeft.
> Alleen de officiële bekendmaking telt.

## Een voorbeeld

Art. 151b lid 1 van de Gemeentewet laat de officier van justitie bevoegdheden uit een andere wet
gebruiken. Die staan nog niet in Lean. Dat leg je zo vast:

```lean
/-- Art. 151b lid 1, tweede zin: de bevoegdheden van de officier van justitie uit de Wet wapens
en munitie, als (artikel, lid). -/
@[artikel "151b" 1]
def art151b_lid1_officierBevoegdheden : List (Nat × Nat) := [(50, 3), (51, 3), (52, 3)]

vereist WetWapensEnMunitie art "50" lid 3 voor art151b_lid1_officierBevoegdheden
  omdat "lid 1: de officier van justitie kan deze bevoegdheid toepassen"
```

`@[artikel]` zegt welk artikel een definitie vastlegt. `vereist` zegt welke bepaling uit een andere
regeling nog nodig is, ook als die nog niet bestaat in Lean. Gebruikt een definitie al iets uit een
andere regeling, dan ziet Lean dat zelf en hoef je niets op te schrijven.

## Rechtspraak toetsen

Een rechter past het recht toe. Onder [`Rechtspraak/`](Rechtspraak/README.md) staan uitspraken die we aan de wet toetsen:
volgt de beslissing uit de wet en uit wat de rechter heeft vastgesteld? Zo niet, dan laat Lean zien welke stap ontbreekt.
De eerste zaak gaat over [consulaire bijstand aan een ziek kind in Gaza](Rechtspraak/GerechtshofDenHaag/ConsulaireBijstandGazaHof2026/README.md).
Een kleinere zaak, waarin de motivering de beslissing wel draagt, gaat over [€ 8 aan aanmaningskosten](Rechtspraak/GerechtshofArnhemLeeuwarden/AanmaningskostenRenkumHof2025/README.md).
Twee uitspraken die elkaar tegenspreken, gaan over [de afschaffing van de dwangsom in asielzaken](Rechtspraak/RechtbankDenHaag/DwangsomAsielHaarlemRb2026/README.md).
Een winnares die haar prijs opeist uit een loterij zonder vergunning, staat in [de zaak Bella d'Or](Rechtspraak/RechtbankRoermond/LoterijprijsBellaDorRb2002/README.md).
Waarom de slimme bril van Meta niet meer mag worden verkocht, en wie haar nog mag dragen, staat bij [het verkoopverbod van december 2026](Rechtspraak/RechtbankAmsterdam/MetaBrilOfflimitsRb2026/README.md).

## Welke wet is nodig voor welke wet?

```sh
lake build                                         # controleert alle bewijzen; de eerste keer enkele minuten
lake exe wetgeving nodig Alcoholwet                # wat de Alcoholwet nodig heeft, en in welke volgorde
lake exe wetgeving nodig APVNissewaard2020 2:34b   # hetzelfde voor één artikel
lake exe wetgeving gebruikt-door Gemeentewet       # wat van de Gemeentewet afhangt
lake exe wetgeving volgende                        # wat nog ontbreekt, het meest gevraagde eerst
lake exe wetgeving dekking Opiumwet                # welke artikelen al in Lean staan
lake exe wetgeving kwaliteit                       # welke regels nog los staan, zonder stelling of gebruiker
lake exe wetgeving verbeter Gemeentewet            # wat daar te koppelen of te bewijzen valt
lake exe wetgeving vermeldingen Gemeentewet        # toelichtingen die een andere wet noemen zonder koppeling
lake exe wetgeving zonder-label Gemeentewet        # definities die op een artikel lijken, zonder label
```

Een nodige bepaling is **open** (staat niet in Lean), **beschikbaar** (staat er wel, maar niets verbindt haar nog met de
vragende regel) of **gekoppeld** (de regel rekent ermee, of een stelling gaat over allebei).

Je hebt alleen [elan](https://github.com/leanprover/elan) nodig; dat installeert de juiste Lean-versie.
Het project gebruikt geen Mathlib. De scripts die officiële bronnen ophalen, vragen Python 3.

## Indeling

```
Wetgeving/
  Internationaal/             verdragen
  Europa/                     verordeningen en richtlijnen
  Rijk/                       wetten, besluiten en ministeriële regelingen
  Provincie/ZuidHolland/
  Waterschap/HollandseDelta/
  Gemeente/Nissewaard/        de APV en de besluiten die erop berusten
Rechtspraak/                  uitspraken, per rechterlijke instantie
Bronnen/                      wat geen regelgeving is, zoals een richtlijn van het RIVM of een collecterooster
  Ministeries/                de stamboom van de ministeries, berekend uit de besluiten in Bekendmakingen
Bekendmakingen/               besluiten uit het Staatsblad en de Staatscourant die geen regels stellen, zoals over ministeries
Basis/                        gedeelde begrippen: datum en tijd, looptijd, artikeltags
tools/                        `lake exe wetgeving` en de scripts die officiële bronnen ophalen
```

Elke regeling heeft een eigen map met daarin:

| Bestand | Inhoud |
|---|---|
| `Regeling.lean` | naam, soort, officieel nummer, versie en link naar het Staatsblad; importeert alle modules van de regeling |
| `README.md` | wat is uitgewerkt, welke keuzes zijn gemaakt en wat ontbreekt |
| `BEVINDINGEN.md` | fouten en onduidelijkheden in de tekst, als die er zijn |
| `H01/`, `H02/`, … | de artikelen per hoofdstuk |
| `Samenhang/` | bewijzen over het verband tussen artikelen of met andere regelingen |
| `Scenarios/` | verzonnen gevallen, één per bestand |
| `bron/artikelen.txt` | de officiële artikelnummers, waar beschikbaar |

Een regeling staat pas in dit project als er regels van in Lean staan of als een andere regeling haar nodig
heeft. Een goed beginpunt is de [APV Nissewaard](Wetgeving/Gemeente/Nissewaard/APVNissewaard2020/README.md).

## Meedoen

Zie [CONTRIBUTING.md](CONTRIBUTING.md). Een fout in de weergave van een wet melden helpt ook, liefst met het
artikel en een voorbeeld waarin de uitkomst niet klopt.

## Licentie

[CC0 1.0](LICENSE): alles mag, zonder voorwaarden of naamsvermelding. Op wetten en besluiten zelf rust
geen auteursrecht (art. 11 Auteurswet).
