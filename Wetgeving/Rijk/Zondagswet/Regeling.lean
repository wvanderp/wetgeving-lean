import Basis.Regeling
import Wetgeving.Rijk.Zondagswet.H01.Kalender
import Wetgeving.Rijk.Zondagswet.H01.Slotbepalingen
import Wetgeving.Rijk.Zondagswet.H01.Verboden
import Wetgeving.Rijk.Zondagswet.Samenhang.Gemeentewet
import Wetgeving.Rijk.Zondagswet.Samenhang.WetOpenbareManifestaties

/-! # Zondagswet -/

namespace Wetgeving.Zondagswet

def regeling : Regelingsgegevens where
  naam := "Zondagswet"
  soort := .wet
  id := some "BWBR0002120"
  toestand := some "1994-04-01"
  bron := some "https://wetten.overheid.nl/BWBR0002120/2024-02-09"
  staatsblad := [{ jaar := 1953, nummer := "490", link := some "https://zoek.officielebekendmakingen.nl/stb-1953-490.html" }]

end Wetgeving.Zondagswet
