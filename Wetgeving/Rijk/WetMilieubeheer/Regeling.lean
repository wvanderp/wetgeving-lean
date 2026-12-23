import Basis.Regeling
import Wetgeving.Rijk.WetMilieubeheer.H01.Inrichting
import Wetgeving.Rijk.WetMilieubeheer.H10.Afvalstoffen

/-! # Wet milieubeheer -/

namespace Wetgeving.WetMilieubeheer

def regeling : Regelingsgegevens where
  naam := "Wet milieubeheer"
  soort := .wet
  id := some "BWBR0003245"
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0003245/2024-02-09"

end Wetgeving.WetMilieubeheer
