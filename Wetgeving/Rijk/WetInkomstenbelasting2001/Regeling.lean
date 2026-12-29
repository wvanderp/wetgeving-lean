import Basis.Regeling
import Wetgeving.Rijk.WetInkomstenbelasting2001.H05.SparenEnBeleggen

/-! # Wet inkomstenbelasting 2001 -/

namespace Wetgeving.WetInkomstenbelasting2001

def regeling : Regelingsgegevens where
  naam := "Wet inkomstenbelasting 2001"
  soort := .wet
  id := some "BWBR0011353"
  toestand := some "2026-02-21"
  bron := some "https://wetten.overheid.nl/BWBR0011353/2026-02-21"
  staatsblad := [{ jaar := 2000, nummer := "215", link := some "https://zoek.officielebekendmakingen.nl/stb-2000-215.html" }]

end Wetgeving.WetInkomstenbelasting2001
