import Basis.Regeling

/-! # Wet tarieven in strafzaken -/

namespace Wetgeving.WetTarievenInStrafzaken

def regeling : Regelingsgegevens where
  naam := "Wet tarieven in strafzaken"
  soort := .wet
  id := some "BWBR0002406"
  toestand := some "2025-07-01"
  staatsblad := [{ jaar := 1963, nummer := "130", link := some "https://zoek.officielebekendmakingen.nl/stb-1963-130.html" }]

end Wetgeving.WetTarievenInStrafzaken
