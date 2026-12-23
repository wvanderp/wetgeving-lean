import Basis.Regeling
import Wetgeving.Rijk.RegelingVoertuigen.H01.Kampeerwagen

/-! # Regeling voertuigen -/

namespace Wetgeving.RegelingVoertuigen

def regeling : Regelingsgegevens where
  naam := "Regeling voertuigen"
  soort := .ministerieleRegeling
  id := some "BWBR0025798"
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0025798/2024-02-09"

end Wetgeving.RegelingVoertuigen
