import Basis.Regeling
import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking
import Wetgeving.Rijk.Bekendmakingswet.H01.Beschikbaarheid
import Wetgeving.Rijk.Bekendmakingswet.H01.Kennisgeving
import Wetgeving.Rijk.Bekendmakingswet.Samenhang.Grondwet

/-! # Bekendmakingswet -/

namespace Wetgeving.Bekendmakingswet

def regeling : Regelingsgegevens where
  naam := "Bekendmakingswet"
  soort := .wet
  id := some "BWBR0004287"
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0004287/2024-02-09"
  staatsblad := [{ jaar := 1988, nummer := "18", link := some "https://zoek.officielebekendmakingen.nl/stb-1988-18.html" }]

end Wetgeving.Bekendmakingswet
