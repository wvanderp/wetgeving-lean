import Basis.Regeling

/-! # Wet militaire strafrechtspraak -/

namespace Wetgeving.WetMilitaireStrafrechtspraak

def regeling : Regelingsgegevens where
  naam := "Wet militaire strafrechtspraak"
  soort := .wet
  id := some "BWBR0004789"
  toestand := some "2020-04-01"
  staatsblad := [{ jaar := 1990, nummer := "370", link := some "https://zoek.officielebekendmakingen.nl/stb-1990-370.html" }]

end Wetgeving.WetMilitaireStrafrechtspraak
