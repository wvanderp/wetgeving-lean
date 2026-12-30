import Basis.Regeling
import Wetgeving.Rijk.BesluitPandbeleningsvergoeding.H01.Percentage

/-! # Besluit percentage pandbeleningsvergoeding -/

namespace Wetgeving.BesluitPandbeleningsvergoeding

def regeling : Regelingsgegevens where
  naam := "Besluit percentage pandbeleningsvergoeding"
  soort := .amvb
  id := some "BWBR0034949"
  toestand := some "2014-07-01"
  staatsblad := [{ jaar := 2014, nummer := "123", link := some "https://zoek.officielebekendmakingen.nl/stb-2014-123.html" }]

end Wetgeving.BesluitPandbeleningsvergoeding
