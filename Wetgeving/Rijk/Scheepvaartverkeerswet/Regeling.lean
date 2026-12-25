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
  toestand := some "2021-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0004364/2024-02-09"

end Wetgeving.Scheepvaartverkeerswet
