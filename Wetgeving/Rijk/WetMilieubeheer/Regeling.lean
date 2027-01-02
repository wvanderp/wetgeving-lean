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
  toestand := some "2027-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0003245/2027-01-01"
  staatsblad := [{ jaar := 1979, nummer := "442", link := some "https://zoek.officielebekendmakingen.nl/stb-1979-442.html" }]

end Wetgeving.WetMilieubeheer
