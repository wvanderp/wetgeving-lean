import Basis.Regeling
import Wetgeving.Rijk.Dienstenwet.H01.Toepassing
import Wetgeving.Rijk.Dienstenwet.H05.Fictie

/-! # Dienstenwet -/

namespace Wetgeving.Dienstenwet

def regeling : Regelingsgegevens where
  naam := "Dienstenwet"
  soort := .wet
  id := some "BWBR0026759"
  toestand := some "2026-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0026759/2026-01-01"
  staatsblad := [{ jaar := 2009, nummer := "503", link := some "https://zoek.officielebekendmakingen.nl/stb-2009-503.html" }]

end Wetgeving.Dienstenwet
