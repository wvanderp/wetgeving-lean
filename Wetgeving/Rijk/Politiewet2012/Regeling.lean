import Basis.Regeling
import Wetgeving.Rijk.Politiewet2012.H01.Politie
import Wetgeving.Rijk.Politiewet2012.H02.Gezag
import Wetgeving.Rijk.Politiewet2012.H07.Klachten

/-! # Politiewet 2012 -/

namespace Wetgeving.Politiewet2012

def regeling : Regelingsgegevens where
  naam := "Politiewet 2012"
  soort := .wet
  id := some "BWBR0031788"
  toestand := some "2026-06-12"
  bron := some "https://wetten.overheid.nl/BWBR0031788/2026-06-12"
  staatsblad := [{ jaar := 2012, nummer := "315", link := some "https://zoek.officielebekendmakingen.nl/stb-2012-315.html" }]

end Wetgeving.Politiewet2012
