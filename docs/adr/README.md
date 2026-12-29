# Architectuurbesluiten (ADR's)

Een ADR (*architecture decision record*) legt één keuze vast: wat is er gekozen, waarom, en wat is afgewezen. Hoe je volgens die
keuzes werkt, staat in [CONTRIBUTING.md](../../CONTRIBUTING.md) en [AGENTS.md](../../AGENTS.md).

De eerste 23 zijn op 25 december 2026 achteraf geschreven, uit de commits en de gesprekken met de agents. Was een reden niet te
vinden, dan staat dat erbij. "De beheerder" is de eigenaar van deze repo; "agent" is een AI die in opdracht werkte.

## Overzicht

| Nr. | Keuze | Status |
|---|---|---|
| 0001 | [Het project is in het Nederlands](0001-nederlands-als-projecttaal.md) | geldt |
| 0002 | [Geen Mathlib](0002-geen-mathlib.md) | geldt |
| 0003 | [Een oordeel van een mens is invoer, geen berekening](0003-open-normen-als-invoer.md) | geldt |
| 0004 | [Alleen uitwerken wat de APV nodig heeft](0004-alleen-wat-de-apv-nodig-heeft.md) | vervangen door [0006](0006-heel-het-nederlandse-recht.md) |
| 0005 | [Geen nagebootste afhankelijkheden](0005-geen-nagebootste-afhankelijkheden.md) | geldt |
| 0006 | [Het doel is het hele Nederlandse recht](0006-heel-het-nederlandse-recht.md) | geldt |
| 0007 | [Eén map per regeling, geordend naar wie haar maakt](0007-een-map-per-regeling.md) | geldt |
| 0008 | [Een lege regeling staat er alleen in als iets haar nodig heeft](0008-geen-lege-regelingen.md) | geldt |
| 0009 | [Een hogere regeling steunt niet op een gemeentelijke](0009-hoger-steunt-niet-op-gemeentelijk.md) | geldt |
| 0010 | [Afhankelijkheden staan in Lean zelf](0010-afhankelijkheden-in-lean.md) | geldt |
| 0011 | [Geen gaten in bewijzen](0011-geen-gaten-in-bewijzen.md) | geldt |
| 0012 | [Alles is vrij te gebruiken onder CC0](0012-cc0-licentie.md) | geldt |
| 0013 | [Wettekst komt altijd uit de officiële bron](0013-officiele-bron.md) | geldt |
| 0014 | [Alle wetten in de versie van 9 februari 2024](0014-vaste-peildatum-2024.md) | vervangen door [0023](0023-het-recht-dat-nu-geldt.md) |
| 0015 | [Een uitspraak toetst het recht en maakt het niet](0015-rechtspraak-toetst-het-recht.md) | geldt |
| 0016 | [Een uitspraak wordt getoetst aan het recht van haar eigen datum](0016-uitspraak-naar-recht-van-haar-datum.md) | geldt |
| 0017 | [Al het werk komt op `main` en gaat naar GitHub](0017-alles-naar-main.md) | geldt |
| 0018 | [Een artikel is pas af als het met andere regels meedoet](0018-samenhang-bewijzen.md) | geldt |
| 0019 | [De gemeten kwaliteit mag niet achteruitgaan](0019-kwaliteit-gaat-niet-achteruit.md) | geldt |
| 0020 | [Vier soorten beurten, om de beurt](0020-vier-soorten-beurten.md) | geldt |
| 0021 | [Wetten over dezelfde persoon rekenen met dezelfde persoon](0021-een-persoon-door-meer-wetten.md) | geldt |
| 0022 | [Elk nieuw scenario krijgt een eigen bestand](0022-scenarios-in-eigen-bestand.md) | geldt |
| 0023 | [Het project volgt het recht dat nu geldt](0023-het-recht-dat-nu-geldt.md) | geldt |
| 0024 | [Een verkeerde verwijzing staat in Lean](0024-verkeerde-verwijzingen-in-lean.md) | geldt |
| 0025 | [De geschiedenis van de ministeries volgt uit de besluiten](0025-geschiedenis-van-ministeries.md) | geldt |
| 0026 | [Elke wet heeft een link naar het Staatsblad](0026-link-naar-het-staatsblad.md) | geldt |

## Wanneer schrijf je een nieuwe?

Schrijf een ADR als je een keuze maakt die voor meer dan één regeling geldt, en iemand later kan vragen: waarom zo? Bijvoorbeeld bij een
nieuwe afspraak, een andere indeling, een nieuwe controle of als je een oude keuze terugdraait.

Niet nodig is een ADR voor een nieuwe wet, een herstelde fout of de lezing van één artikel. Een gekozen lezing staat in de README van
die regeling.

## Hoe?

- Neem het volgende nummer: `docs/adr/0025-korte-naam.md`. Eén keuze per bestand, liefst minder dan een pagina.
- Gebruik dezelfde kopjes als de andere: status, datum, wie, context, besluit, gevolgen en afgewezen alternatieven. Zijn er geen
  alternatieven genoemd, laat dat kopje dan weg.
- Zeg of de beheerder of een agent koos. Verzin geen reden; schrijf op dat zij ontbreekt.
- Vervangt de keuze een oude, zet bij de oude dan "vervangen door" met een link. Verwijder de oude niet.
- De repo is openbaar: geen namen, adressen of andere privégegevens.
- Zet de ADR in het overzicht hierboven.
