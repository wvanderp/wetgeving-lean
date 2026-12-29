import Basis.Regeling

/-! # Pensioenwet -/

namespace Wetgeving.Pensioenwet

def regeling : Regelingsgegevens where
  naam := "Pensioenwet"
  soort := .wet
  id := some "BWBR0020809"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 2006, nummer := "705", link := some "https://zoek.officielebekendmakingen.nl/stb-2006-705.html" }]

end Wetgeving.Pensioenwet
