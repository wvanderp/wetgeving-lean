import Basis.Regeling
import Wetgeving.Rijk.WetPersonenvervoer2000.H04.Reizigers

/-! # Wet personenvervoer 2000 -/

namespace Wetgeving.WetPersonenvervoer2000

def regeling : Regelingsgegevens where
  naam := "Wet personenvervoer 2000"
  soort := .wet
  id := some "BWBR0011470"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0011470/2026-07-01"
  staatsblad := [{ jaar := 2000, nummer := "314", link := some "https://zoek.officielebekendmakingen.nl/stb-2000-314.html" }]

end Wetgeving.WetPersonenvervoer2000
