import Basis.Regeling
import Wetgeving.Rijk.WetOpDeKansspelen.Samenhang.EconomischeDelicten
import Wetgeving.Rijk.WetOpDeKansspelen.Scenarios.MinderjarigeWintDeStaatsloterij
import Wetgeving.Rijk.WetOpDeKansspelen.Scenarios.WintDeStaatsloterij
import Wetgeving.Rijk.WetOpDeKansspelen.Scenarios.WintIllegaleLoterij
import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Deelnemen
import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Kansspel
import Wetgeving.Rijk.WetOpDeKansspelen.Titel2.Staatsloterij
import Wetgeving.Rijk.WetOpDeKansspelen.Titel5a.Speelautomaten
import Wetgeving.Rijk.WetOpDeKansspelen.Titel6.Sancties
import Wetgeving.Rijk.WetOpDeKansspelen.Titel7.Speelschuld
import Wetgeving.Rijk.WetOpDeKansspelen.Verwijzingen

/-! # Wet op de kansspelen -/

namespace Wetgeving.WetOpDeKansspelen

def regeling : Regelingsgegevens where
  naam := "Wet op de kansspelen"
  soort := .wet
  id := some "BWBR0002469"
  toestand := some "2025-02-12"
  bron := some "https://wetten.overheid.nl/BWBR0002469/2025-02-12"
  staatsblad := [{ jaar := 1964, nummer := "483", link := some "https://zoek.officielebekendmakingen.nl/stb-1964-483.html" }]

end Wetgeving.WetOpDeKansspelen
