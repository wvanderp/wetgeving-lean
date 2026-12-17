# APV Nissewaard in Lean 4

Een formalisering van de **Algemene plaatselijke verordening Nissewaard 2020** in
[Lean 4](https://lean-lang.org). Dat maakt drie dingen mogelijk:

* elke regel **eenduidig** vastleggen (wat betekent "tussen 01.00 en 06.00 uur" precies?);
* **eigenschappen bewijzen** (lid 1 en lid 5 van art. 2:29 zeggen hetzelfde; een beslistermijn
  is nooit langer dan 16 weken);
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
TODO.md                    openstaande verwijzingen en volgende hoofdstukken
wetgeving/                 bron en afbakening per externe regeling
```

## Gebruik

```sh
lake build                                          # alles typecheckt = alle bewijzen kloppen
python -I tools/extract.py bron/CVDR639813_8.xml    # brontekst opnieuw genereren
python -I tools/coverage.py                         # COVERAGE.md bijwerken
```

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
6. **Geen `sorry`** in de hoofdtak. Wat nog niet af is, krijgt een `TODO`-commentaar.

## Stand

Hoofdstuk 1 bevat alle zeven geldende artikelen. Artikel 1:3 is vervallen.
Zie [de bevindingen voor hoofdstuk 1](ApvNissewaard/H1/BEVINDINGEN_H1.md) en
[COVERAGE.md](COVERAGE.md) voor de dekking per artikel.

## Mogelijke volgende stappen

- Werk de externe definities uit aan de hand van [TODO.md](TODO.md).
- Afdeling 2.4 (openbare inrichtingen, 2:27–2:33) afmaken; 2:30 bouwt voort op 2:29.
- 2:73 vuurwerk (tijdvensters rond de jaarwisseling) en 4:2–4:4 festiviteiten (aantallen per jaar).
- Een echte kalender (datum + tijd, zomertijd volgens 2:29 lid 8).
- Uitvoerbare beslisfuncties (`Decidable`), zodat je een concrete situatie kunt laten toetsen.
