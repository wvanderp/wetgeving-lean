import Basis.Regeling

/-! # Kadasterwet -/

namespace Wetgeving.Kadasterwet

def regeling : Regelingsgegevens where
  naam := "Kadasterwet"
  soort := .wet
  id := some "BWBR0004541"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 1989, nummer := "186", link := some "https://zoek.officielebekendmakingen.nl/stb-1989-186.html" }]

end Wetgeving.Kadasterwet
