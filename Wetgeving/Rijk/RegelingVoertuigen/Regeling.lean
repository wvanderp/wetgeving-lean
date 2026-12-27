import Basis.Regeling
import Wetgeving.Rijk.RegelingVoertuigen.H01.BijzondereBromfiets
import Wetgeving.Rijk.RegelingVoertuigen.H01.Kampeerwagen
import Wetgeving.Rijk.RegelingVoertuigen.H05.Striping
import Wetgeving.Rijk.RegelingVoertuigen.Verwijzingen

/-! # Regeling voertuigen -/

namespace Wetgeving.RegelingVoertuigen

def regeling : Regelingsgegevens where
  naam := "Regeling voertuigen"
  soort := .ministerieleRegeling
  id := some "BWBR0025798"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0025798/2026-07-01"

end Wetgeving.RegelingVoertuigen
