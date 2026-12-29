import Basis.Regeling

/-! # Zorgverzekeringswet -/

namespace Wetgeving.Zorgverzekeringswet

def regeling : Regelingsgegevens where
  naam := "Zorgverzekeringswet"
  soort := .wet
  id := some "BWBR0018450"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 2005, nummer := "358", link := some "https://zoek.officielebekendmakingen.nl/stb-2005-358.html" }]

end Wetgeving.Zorgverzekeringswet
