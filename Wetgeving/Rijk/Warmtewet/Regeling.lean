import Basis.Regeling

/-! # Warmtewet -/

namespace Wetgeving.Warmtewet

def regeling : Regelingsgegevens where
  naam := "Warmtewet"
  soort := .wet
  id := some "BWBR0033729"
  vervallen := some "2027-01-01"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 2013, nummer := "325", link := some "https://zoek.officielebekendmakingen.nl/stb-2013-325.html" }]

end Wetgeving.Warmtewet
