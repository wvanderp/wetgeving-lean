import Basis.Regeling

/-! # Gratiewet -/

namespace Wetgeving.Gratiewet

def regeling : Regelingsgegevens where
  naam := "Gratiewet"
  soort := .wet
  id := some "BWBR0004257"
  toestand := some "2021-04-01"
  staatsblad := [{ jaar := 1987, nummer := "598", link := some "https://zoek.officielebekendmakingen.nl/stb-1987-598.html" }]

end Wetgeving.Gratiewet
