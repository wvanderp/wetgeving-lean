import Basis.Regeling
import Wetgeving.Rijk.Scheepvaartverkeerswet.H01.Begrippen
import Wetgeving.Rijk.Scheepvaartverkeerswet.H02.Verkeerstekens
import Wetgeving.Rijk.Scheepvaartverkeerswet.H07.Alcohol

/-! # Scheepvaartverkeerswet -/

namespace Wetgeving.Scheepvaartverkeerswet

def regeling : Regelingsgegevens where
  naam := "Scheepvaartverkeerswet"
  soort := .wet
  id := some "BWBR0004364"
  toestand := some "2026-06-04"
  bron := some "https://wetten.overheid.nl/BWBR0004364/2026-06-04"
  staatsblad := [{ jaar := 1988, nummer := "352", link := some "https://zoek.officielebekendmakingen.nl/stb-1988-352.html" }]

end Wetgeving.Scheepvaartverkeerswet
