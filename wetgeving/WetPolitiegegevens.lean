-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Wet politiegegevens

Verwijzingen en taken: `wetgeving/WetPolitiegegevens/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetPolitiegegevens/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetPolitiegegevens

def regeling : Regelingsgegevens where
  map := "WetPolitiegegevens"
  naam := "Wet politiegegevens"
  id := some "BWBR0022463"
  bron := some "https://wetten.overheid.nl/BWBR0022463/2024-02-09"

end Wetgeving.WetPolitiegegevens
