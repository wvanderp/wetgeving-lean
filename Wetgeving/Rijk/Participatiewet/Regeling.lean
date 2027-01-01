import Basis.Regeling

/-! # Participatiewet -/

namespace Wetgeving.Participatiewet

def regeling : Regelingsgegevens where
  naam := "Participatiewet"
  soort := .wet
  id := some "BWBR0015703"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 2003, nummer := "375", link := some "https://zoek.officielebekendmakingen.nl/stb-2003-375.html" }]

end Wetgeving.Participatiewet
