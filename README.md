# APV Nissewaard in Lean 4

Een formalisering van de **Algemene plaatselijke verordening Nissewaard 2020** in
[Lean 4](https://lean-lang.org). Dat maakt drie dingen mogelijk:

* elke regel **eenduidig** vastleggen (wat betekent "tussen 01.00 en 06.00 uur" precies?);
* **eigenschappen bewijzen** (lid 1 en lid 5 van art. 2:29 zeggen hetzelfde; de termijn van
  art. 1:2 bedraagt vóór opschorting en kalendercorrectie ten hoogste 16 weken);
* **fouten en onduidelijkheden** in de tekst vinden en bijhouden ([BEVINDINGEN.md](BEVINDINGEN.md)).

Bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8), geldend vanaf
09-02-2024. De officiële XML staat in `bron/`.

## Structuur

```
bron/CVDR639813_8.xml      officiële XML (lokaleregelgeving.overheid.nl)
bron/artikelen.json        per artikel: nummer, hoofdstuk, afdeling, titel, tekst   (gegenereerd)
bron/tekst/H1..H6.md       leesbare brontekst per hoofdstuk                         (gegenereerd)
ApvNissewaard/Basis/       gedeelde begrippen: tijd, bestuursorganen, aanvragen
ApvNissewaard/H1/ … H6/    formalisering per hoofdstuk
tools/extract.py           XML → json + markdown
tools/coverage.py          schrijft COVERAGE.md (welke artikelen zijn al gedaan)
BEVINDINGEN.md             gevonden fouten, onduidelijkheden en interpretatiekeuzes
TODO.md                    register van verwijzingen en niet gevonden besluiten
wetgeving/<Regeling>/      per externe regeling: README (bron, verwijzingen, taken)
  H01/ … H10/              Lean-formalisering per hoofdstuk van die regeling
wetgeving/<Regeling>.lean  rootmodule met regelingsgegevens                     (gegenereerd)
wetgeving/Basis/           gedeelde begrippen voor alle regelingen (dagen, regelingsgegevens)
wetgeving.lean             importeert alle regelingen                           (gegenereerd)
tools/wetgeving.py         sync, nieuwe hoofdstukken, afhankelijkheidsboom
tools/Afhankelijkheden.lean  `lake exe afhankelijkheden`: formele verwijzingen uit Lean
AFHANKELIJKHEDEN.md        boom van regelingen vanaf de APV                      (gegenereerd)
```

De regelingen onder `wetgeving/` vormen een eigen Lean-bibliotheek (`Wetgeving`), los van de
APV. Code van een regeling staat in `namespace Wetgeving.<Regeling>` (de Awb gebruikt de
afkorting `Wetgeving.Awb`); de APV importeert de hoofdstukmodules die zij nodig heeft.

## Gebruik

```sh
lake build                                          # alles typecheckt = alle bewijzen kloppen
python -I tools/extract.py bron/CVDR639813_8.xml    # brontekst opnieuw genereren
python -I tools/coverage.py                         # COVERAGE.md bijwerken
python -I tools/wetgeving.py sync [--check]         # rootmodules van de regelingen bijwerken
python -I tools/wetgeving.py nieuw Gemeentewet 4 Termijnen   # wetgeving/Gemeentewet/H04/Termijnen.lean
python -I tools/wetgeving.py graaf                  # AFHANKELIJKHEDEN.md bijwerken
```

### Afhankelijkheidsboom

`tools/wetgeving.py graaf` bouwt de boom met de APV als wortel uit twee bronnen:

* **gepland**: de README's van de regelingen. De secties `## Hoofdstuk n` en de inleiding geven
  de APV-artikelen die naar een regeling verwijzen; links naar `../<Regeling>/README.md` geven
  verwijzingen tussen regelingen.
* **formeel**: `lake exe afhankelijkheden` laadt de gebouwde modules en geeft voor elke
  declaratie de constanten uit een andere regeling die zij gebruikt, op artikelniveau
  (`Apv.H1.art1_2_…` → `Wetgeving.Awb.art4_15_…`). Dat is Lean's eigen gebruiksgraaf, dus hij
  klopt per definitie met de code.

Elke regeling die de APV-tekst nodig heeft, staat in Lean en is vanaf de APV bereikbaar. De overige
regelingen (⚪) noemt alleen de toelichting, of het zijn verwijzingen binnen de APV.

Vereist: [elan](https://github.com/leanprover/elan). De Lean-versie staat in `lean-toolchain`.
Er is (nog) geen afhankelijkheid van Mathlib.

## Conventies

1. **Namen volgen het artikelnummer**: `art2_29_lid1_inrichtingGesloten` hoort bij art. 2:29 lid 1.
   `tools/coverage.py` herkent artikelen aan dat voorvoegsel.
2. **Elke definitie citeert de bron** in de docstring (artikel en lid).
3. **Open normen** ("in het belang van de openbare orde", "behoorlijke behandeling mogelijk")
   worden **parameters**, geen definities. De APV laat het oordeel aan een bestuursorgaan;
   de formalisering legt alleen de structuur vast. Zie `Art1_8_Oordeel`.
4. **Interpretatiekeuzes** staan op één plek, met uitleg, en worden genoemd in BEVINDINGEN.md.
5. **Verboden** worden predicaten op een situatie (`… → Prop`). Een overtreding is dan
   "verbod geldt ∧ geen ontheffing".
6. **Geen `sorry`** in de hoofdtak.
7. **Geen nagebootste afhankelijkheden**: beslist een andere wet, een lokaal besluit of een ander
   APV-artikel, dan rekent de regel met dat artikel. Invoer is alleen een feit, een open norm of een
   besluit dat niet is gevonden (`ApvNissewaard/H2/Aanwijzing.lean`).

## Stand

Hoofdstuk 1 bevat alle zeven geldende artikelen. Artikel 1:3 is vervallen.
Hoofdstuk 2 bevat alle 88 geldende artikelen. Negentien artikelen zijn vervallen en 2:65 is gereserveerd.
Hoofdstuk 3 bevat alle 23 geldende artikelen. Artikel 3:16 is gereserveerd.
Hoofdstuk 4 bevat alle twintig geldende artikelen. Vier artikelen zijn vervallen.
Hoofdstuk 5 bevat alle 33 geldende artikelen. Zeven artikelen zijn vervallen.
Hoofdstuk 6 bevat alle zeven geldende artikelen.
Zie de bevindingen voor [hoofdstuk 1](ApvNissewaard/H1/BEVINDINGEN_H1.md),
[hoofdstuk 2](ApvNissewaard/H2/BEVINDINGEN_H2.md), [hoofdstuk 3](ApvNissewaard/H3/BEVINDINGEN_H3.md),
[hoofdstuk 4](ApvNissewaard/H4/BEVINDINGEN_H4.md), [hoofdstuk 5](ApvNissewaard/H5/BEVINDINGEN_H5.md)
en [hoofdstuk 6](ApvNissewaard/H6/BEVINDINGEN_H6.md).
[COVERAGE.md](COVERAGE.md) toont de dekking per artikel.

Van de 157 regelingen in `wetgeving/` staan er 107 in Lean, elk voor zover de APV ze nodig heeft, en
alle 107 zijn vanaf de APV bereikbaar ([AFHANKELIJKHEDEN.md](AFHANKELIJKHEDEN.md)).
`ApvNissewaard/H6/Gedragsnormen.lean` bevat alle verboden en plichten, zodat 6:1 rekent met de
overtreding die elk artikel zelf bepaalt.

## Mogelijke volgende stappen

- Voeg een besluit toe zodra het gevonden is; [TODO.md](TODO.md) noemt de ontbrekende besluiten.
- Vergelijk een nieuwe APV-versie met deze. Bewijzen die breken, wijzen de verschoven verwijzingen aan.
