import Basis.Regeling

/-! # Mijnbouwwet -/

namespace Wetgeving.Mijnbouwwet

def regeling : Regelingsgegevens where
  naam := "Mijnbouwwet"
  soort := .wet
  id := some "BWBR0014168"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 2002, nummer := "542", link := some "https://zoek.officielebekendmakingen.nl/stb-2002-542.html" }]

end Wetgeving.Mijnbouwwet
