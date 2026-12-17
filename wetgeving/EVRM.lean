-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Europees Verdrag voor de Rechten van de Mens

Verwijzingen en taken: `wetgeving/EVRM/README.md`. Formalisering per hoofdstuk in
`wetgeving/EVRM/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.EVRM

def regeling : Regelingsgegevens where
  map := "EVRM"
  naam := "Europees Verdrag voor de Rechten van de Mens"
  id := none
  bron := some "https://wetten.overheid.nl/BWBV0001000"

end Wetgeving.EVRM
