import Basis.Regeling
import Wetgeving.Rijk.WetPolitiegegevens.H02.DagelijksePolitietaak

/-! # Wet politiegegevens -/

namespace Wetgeving.WetPolitiegegevens

def regeling : Regelingsgegevens where
  naam := "Wet politiegegevens"
  soort := .wet
  id := some "BWBR0022463"
  toestand := some "2026-09-01"
  bron := some "https://wetten.overheid.nl/BWBR0022463/2026-09-01"
  staatsblad := [{ jaar := 2007, nummer := "300", link := some "https://zoek.officielebekendmakingen.nl/stb-2007-300.html" }]

end Wetgeving.WetPolitiegegevens
