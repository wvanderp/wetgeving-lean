import Basis.Regeling

/-! # Jeugdwet -/

namespace Wetgeving.Jeugdwet

def regeling : Regelingsgegevens where
  naam := "Jeugdwet"
  soort := .wet
  id := some "BWBR0034925"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 2014, nummer := "105", link := some "https://zoek.officielebekendmakingen.nl/stb-2014-105.html" }]

end Wetgeving.Jeugdwet
