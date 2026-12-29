import Basis.Regeling

/-! # Uitleveringswet -/

namespace Wetgeving.Uitleveringswet

def regeling : Regelingsgegevens where
  naam := "Uitleveringswet"
  soort := .wet
  id := some "BWBR0002559"
  toestand := some "2025-07-01"
  staatsblad := [{ jaar := 1967, nummer := "139", link := some "https://zoek.officielebekendmakingen.nl/stb-1967-139.html" }]

end Wetgeving.Uitleveringswet
