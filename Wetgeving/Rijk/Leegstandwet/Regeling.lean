import Basis.Regeling

/-! # Leegstandwet -/

namespace Wetgeving.Leegstandwet

def regeling : Regelingsgegevens where
  naam := "Leegstandwet"
  soort := .wet
  id := some "BWBR0003403"
  toestand := some "2024-07-01"
  staatsblad := [{ jaar := 1981, nummer := "337", link := some "https://zoek.officielebekendmakingen.nl/stb-1981-337.html" }]

end Wetgeving.Leegstandwet
