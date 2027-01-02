import Basis.Regeling

/-! # Archiefwet 1995 -/

namespace Wetgeving.Archiefwet1995

def regeling : Regelingsgegevens where
  naam := "Archiefwet 1995"
  soort := .wet
  id := some "BWBR0007376"
  vervallen := some "2027-01-01"
  toestand := some "2024-06-19"
  staatsblad := [{ jaar := 1995, nummer := "276", link := some "https://zoek.officielebekendmakingen.nl/stb-1995-276.html" }]

end Wetgeving.Archiefwet1995
