import Basis.Regeling
import Wetgeving.Rijk.WetOpDeHuurtoeslag.H02.HuurgrensEnNorminkomen

/-! # Wet op de huurtoeslag -/

namespace Wetgeving.WetOpDeHuurtoeslag

def regeling : Regelingsgegevens where
  naam := "Wet op de huurtoeslag"
  soort := .wet
  id := some "BWBR0008659"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 1997, nummer := "197", link := some "https://zoek.officielebekendmakingen.nl/stb-1997-197.html" }]

end Wetgeving.WetOpDeHuurtoeslag
