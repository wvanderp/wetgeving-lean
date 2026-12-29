import Basis.Regeling
import Wetgeving.Rijk.WetArbeidVreemdelingen.H01.Verbod
import Wetgeving.Rijk.WetArbeidVreemdelingen.H01.Weigeringsgronden
import Wetgeving.Rijk.WetArbeidVreemdelingen.Samenhang.Grondwet

/-! # Wet arbeid vreemdelingen -/

namespace Wetgeving.WetArbeidVreemdelingen

def regeling : Regelingsgegevens where
  naam := "Wet arbeid vreemdelingen"
  soort := .wet
  id := some "BWBR0007149"
  toestand := some "2026-06-12"
  bron := some "https://wetten.overheid.nl/BWBR0007149/2026-06-12"
  staatsblad := [{ jaar := 1994, nummer := "959", link := some "https://zoek.officielebekendmakingen.nl/stb-1994-959.html" }]

end Wetgeving.WetArbeidVreemdelingen
