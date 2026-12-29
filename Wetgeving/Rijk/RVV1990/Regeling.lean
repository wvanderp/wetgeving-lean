import Basis.Regeling
import Wetgeving.Rijk.RVV1990.H01.Begrippen
import Wetgeving.Rijk.RVV1990.H02.Signalen

/-! # Reglement verkeersregels en verkeerstekens 1990 -/

namespace Wetgeving.RVV1990

def regeling : Regelingsgegevens where
  naam := "Reglement verkeersregels en verkeerstekens 1990"
  soort := .amvb
  id := some "BWBR0004825"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0004825/2026-07-01"
  staatsblad := [{ jaar := 1990, nummer := "459", link := some "https://zoek.officielebekendmakingen.nl/stb-1990-459.html" }]

end Wetgeving.RVV1990
