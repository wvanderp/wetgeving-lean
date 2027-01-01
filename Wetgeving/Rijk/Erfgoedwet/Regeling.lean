import Basis.Regeling

/-! # Erfgoedwet -/

namespace Wetgeving.Erfgoedwet

def regeling : Regelingsgegevens where
  naam := "Erfgoedwet"
  soort := .wet
  id := some "BWBR0037521"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 2015, nummer := "511", link := some "https://zoek.officielebekendmakingen.nl/stb-2015-511.html" }]

end Wetgeving.Erfgoedwet
