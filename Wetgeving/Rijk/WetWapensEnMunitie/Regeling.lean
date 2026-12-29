import Basis.Regeling
import Wetgeving.Rijk.WetWapensEnMunitie.H01.Wapens
import Wetgeving.Rijk.WetWapensEnMunitie.H06.Verboden
import Wetgeving.Rijk.WetWapensEnMunitie.H11a.Opsporing

/-! # Wet wapens en munitie -/

namespace Wetgeving.WetWapensEnMunitie

def regeling : Regelingsgegevens where
  naam := "Wet wapens en munitie"
  soort := .wet
  id := some "BWBR0008804"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0008804/2026-07-01"
  staatsblad := [{ jaar := 1997, nummer := "292", link := some "https://zoek.officielebekendmakingen.nl/stb-1997-292.html" }]

end Wetgeving.WetWapensEnMunitie
