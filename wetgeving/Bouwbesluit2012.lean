-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Bouwbesluit2012.H01.Logies
import wetgeving.Bouwbesluit2012.H07.BrandgevaarlijkeStoffen

/-!
# Bouwbesluit 2012

Verwijzingen en taken: `wetgeving/Bouwbesluit2012/README.md`. Formalisering per hoofdstuk in
`wetgeving/Bouwbesluit2012/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Bouwbesluit2012

def regeling : Regelingsgegevens where
  map := "Bouwbesluit2012"
  naam := "Bouwbesluit 2012"
  id := some "BWBR0030461"
  bron := some "https://wetten.overheid.nl/BWBR0030461/2023-12-31"

end Wetgeving.Bouwbesluit2012
