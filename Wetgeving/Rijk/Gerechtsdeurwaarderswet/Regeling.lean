import Basis.Regeling

/-! # Gerechtsdeurwaarderswet -/

namespace Wetgeving.Gerechtsdeurwaarderswet

def regeling : Regelingsgegevens where
  naam := "Gerechtsdeurwaarderswet"
  soort := .wet
  id := some "BWBR0012197"
  toestand := some "2025-01-01"
  staatsblad := [{ jaar := 2001, nummer := "70", link := some "https://zoek.officielebekendmakingen.nl/stb-2001-70.html" }]

end Wetgeving.Gerechtsdeurwaarderswet
