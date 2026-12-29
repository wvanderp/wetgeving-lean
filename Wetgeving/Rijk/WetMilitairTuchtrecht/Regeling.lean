import Basis.Regeling

/-! # Wet militair tuchtrecht -/

namespace Wetgeving.WetMilitairTuchtrecht

def regeling : Regelingsgegevens where
  naam := "Wet militair tuchtrecht"
  soort := .wet
  id := some "BWBR0004788"
  toestand := some "2020-04-01"
  bron := some "https://wetten.overheid.nl/BWBR0004788/2024-02-09"
  staatsblad := [{ jaar := 1990, nummer := "367", link := some "https://zoek.officielebekendmakingen.nl/stb-1990-367.html" }]

end Wetgeving.WetMilitairTuchtrecht
