import Basis.Regeling
import Wetgeving.Rijk.BesluitPersonenvervoer2000.H04.Orde

/-! # Besluit personenvervoer 2000 -/

namespace Wetgeving.BesluitPersonenvervoer2000

def regeling : Regelingsgegevens where
  naam := "Besluit personenvervoer 2000"
  soort := .amvb
  id := some "BWBR0011982"
  toestand := some "2025-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0011982/2025-07-01"
  staatsblad := [{ jaar := 2000, nummer := "563", link := some "https://zoek.officielebekendmakingen.nl/stb-2000-563.html" }]

end Wetgeving.BesluitPersonenvervoer2000
