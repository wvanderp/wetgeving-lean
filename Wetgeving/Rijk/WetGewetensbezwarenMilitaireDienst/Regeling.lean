import Basis.Regeling

/-! # Wet gewetensbezwaren militaire dienst -/

namespace Wetgeving.WetGewetensbezwarenMilitaireDienst

def regeling : Regelingsgegevens where
  naam := "Wet gewetensbezwaren militaire dienst"
  soort := .wet
  id := some "BWBR0002386"
  toestand := some "2020-01-01"
  staatsblad := [{ jaar := 1962, nummer := "370", link := some "https://zoek.officielebekendmakingen.nl/stb-1962-370.html" }]

end Wetgeving.WetGewetensbezwarenMilitaireDienst
