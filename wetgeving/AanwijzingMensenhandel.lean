-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Aanwijzing mensenhandel

Verwijzingen en taken: `wetgeving/AanwijzingMensenhandel/README.md`. Formalisering per hoofdstuk in
`wetgeving/AanwijzingMensenhandel/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.AanwijzingMensenhandel

def regeling : Regelingsgegevens where
  map := "AanwijzingMensenhandel"
  naam := "Aanwijzing mensenhandel"
  id := none
  bron := some "https://zoek.officielebekendmakingen.nl/stcrt-2013-16816.html"

end Wetgeving.AanwijzingMensenhandel
