-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Wetboek van Strafvordering

Verwijzingen en taken: `wetgeving/WetboekVanStrafvordering/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetboekVanStrafvordering/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetboekVanStrafvordering

def regeling : Regelingsgegevens where
  map := "WetboekVanStrafvordering"
  naam := "Wetboek van Strafvordering"
  id := some "BWBR0001903"
  bron := some "https://wetten.overheid.nl/BWBR0001903/2024-02-09"

end Wetgeving.WetboekVanStrafvordering
