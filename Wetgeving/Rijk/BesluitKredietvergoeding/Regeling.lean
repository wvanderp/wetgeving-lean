import Basis.Regeling
import Wetgeving.Rijk.BesluitKredietvergoeding.H01.Maximum

/-! # Besluit kredietvergoeding -/

namespace Wetgeving.BesluitKredietvergoeding

def regeling : Regelingsgegevens where
  naam := "Besluit kredietvergoeding"
  soort := .amvb
  id := some "BWBR0005233"
  toestand := some "2024-07-01"
  staatsblad := [{ jaar := 1991, nummer := "549", link := some "https://zoek.officielebekendmakingen.nl/stb-1991-549.html" }]

end Wetgeving.BesluitKredietvergoeding
