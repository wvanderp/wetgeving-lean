import Basis.Regeling
import Wetgeving.Rijk.Bouwbesluit2012.H01.Logies
import Wetgeving.Rijk.Bouwbesluit2012.H07.BrandgevaarlijkeStoffen

/-! # Bouwbesluit 2012 -/

namespace Wetgeving.Bouwbesluit2012

def regeling : Regelingsgegevens where
  naam := "Bouwbesluit 2012"
  soort := .amvb
  id := some "BWBR0030461"
  vervallen := some "2024-01-01"
  toestand := some "2023-09-07"
  bron := some "https://wetten.overheid.nl/BWBR0030461/2023-12-31"
  staatsblad := [{ jaar := 2011, nummer := "416", link := some "https://zoek.officielebekendmakingen.nl/stb-2011-416.html" }]

end Wetgeving.Bouwbesluit2012
