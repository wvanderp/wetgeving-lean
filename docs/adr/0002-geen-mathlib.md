# 0002. Geen Mathlib

- **Status:** geldt
- **Datum:** 17 december 2026
- **Wie:** agent; er is geen besluit van de beheerder gevonden

## Context

Mathlib is de grote wiskundebibliotheek van Lean. Veel Lean-projecten gebruiken haar. De eerste README zei: "Er is (nog) geen
afhankelijkheid van Mathlib." Het begon dus als toestand, niet als regel. Later kwam het als vast gegeven in de README en in
[AGENTS.md](../../AGENTS.md).

## Besluit

Het project gebruikt alleen wat bij Lean zelf hoort. Wat verder nodig is, zoals een kalender, staat in `Basis/`.

## Gevolgen

- Er is geen andere bibliotheek om te downloaden, te bouwen of bij te werken.
- Hulpmiddelen en bewijstactieken uit Mathlib zijn er niet. Soms moet je een klein lemma zelf bewijzen.

**De reden is niet gevonden.** De gevolgen hierboven zijn wat je er nu van merkt, niet de reden van toen. Is Mathlib ergens echt
nodig, leg de vraag dan voor aan de beheerder en schrijf een nieuwe ADR.
