import Basis.Regeling
import Wetgeving.Rijk.WetPolitiegegevens.H02.DagelijksePolitietaak

/-! # Wet politiegegevens -/

namespace Wetgeving.WetPolitiegegevens

def regeling : Regelingsgegevens where
  naam := "Wet politiegegevens"
  soort := .wet
  id := some "BWBR0022463"
  toestand := some "2023-11-01"
  bron := some "https://wetten.overheid.nl/BWBR0022463/2024-02-09"

end Wetgeving.WetPolitiegegevens
