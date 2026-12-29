import Basis.Regeling

/-! # Wet terugvordering staatssteun -/

namespace Wetgeving.WetTerugvorderingStaatssteun

def regeling : Regelingsgegevens where
  naam := "Wet terugvordering staatssteun"
  soort := .wet
  id := some "BWBR0040718"
  toestand := some "2021-01-01"
  staatsblad := [{ jaar := 2018, nummer := "75", link := some "https://zoek.officielebekendmakingen.nl/stb-2018-75.html" }]

end Wetgeving.WetTerugvorderingStaatssteun
