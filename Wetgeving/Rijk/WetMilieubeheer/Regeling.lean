import Basis.Regeling
import Wetgeving.Rijk.WetMilieubeheer.H01.Inrichting
import Wetgeving.Rijk.WetMilieubeheer.H09.Vuurwerkverbod
import Wetgeving.Rijk.WetMilieubeheer.H10.Afvalstoffen
import Wetgeving.Rijk.WetMilieubeheer.Samenhang.Vuurwerkverbod

/-! # Wet milieubeheer -/

namespace Wetgeving.WetMilieubeheer

def regeling : Regelingsgegevens where
  naam := "Wet milieubeheer"
  soort := .wet
  id := some "BWBR0003245"
  toestand := some "2026-11-10"
  bron := some "https://wetten.overheid.nl/BWBR0003245/2026-11-10"

end Wetgeving.WetMilieubeheer
