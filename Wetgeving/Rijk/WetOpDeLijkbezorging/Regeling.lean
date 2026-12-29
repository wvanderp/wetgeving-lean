import Basis.Regeling
import Wetgeving.Rijk.WetOpDeLijkbezorging.H04.As

/-! # Wet op de lijkbezorging -/

namespace Wetgeving.WetOpDeLijkbezorging

def regeling : Regelingsgegevens where
  naam := "Wet op de lijkbezorging"
  soort := .wet
  id := some "BWBR0005009"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0005009/2026-07-01"
  staatsblad := [{ jaar := 1991, nummer := "130", link := some "https://zoek.officielebekendmakingen.nl/stb-1991-130.html" }]

end Wetgeving.WetOpDeLijkbezorging
