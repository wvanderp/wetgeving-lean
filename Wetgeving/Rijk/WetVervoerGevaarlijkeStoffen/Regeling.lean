import Basis.Regeling
import Wetgeving.Rijk.WetVervoerGevaarlijkeStoffen.H01.Reikwijdte

/-! # Wet vervoer gevaarlijke stoffen -/

namespace Wetgeving.WetVervoerGevaarlijkeStoffen

def regeling : Regelingsgegevens where
  naam := "Wet vervoer gevaarlijke stoffen"
  soort := .wet
  id := some "BWBR0007606"
  toestand := some "2025-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0007606/2025-01-01"
  staatsblad := [{ jaar := 1995, nummer := "525", link := some "https://zoek.officielebekendmakingen.nl/stb-1995-525.html" }]

end Wetgeving.WetVervoerGevaarlijkeStoffen
