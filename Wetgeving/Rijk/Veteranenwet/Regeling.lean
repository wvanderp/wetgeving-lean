import Basis.Regeling
import Wetgeving.Rijk.Veteranenwet.H01.Begrippen

/-! # Veteranenwet -/

namespace Wetgeving.Veteranenwet

def regeling : Regelingsgegevens where
  naam := "Veteranenwet"
  soort := .wet
  id := some "BWBR0031401"
  toestand := some "2020-01-01"
  staatsblad := [{ jaar := 2012, nummer := "133", link := some "https://zoek.officielebekendmakingen.nl/stb-2012-133.html" }]

end Wetgeving.Veteranenwet
