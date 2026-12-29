import Basis.Regeling

/-! # Drinkwaterwet -/

namespace Wetgeving.Drinkwaterwet

def regeling : Regelingsgegevens where
  naam := "Drinkwaterwet"
  soort := .wet
  id := some "BWBR0026338"
  toestand := some "2024-01-01"
  staatsblad := [{ jaar := 2009, nummer := "370", link := some "https://zoek.officielebekendmakingen.nl/stb-2009-370.html" }]

end Wetgeving.Drinkwaterwet
