import Basis.Regeling

/-! # Wet veiligheidsonderzoeken -/

namespace Wetgeving.WetVeiligheidsonderzoeken

def regeling : Regelingsgegevens where
  naam := "Wet veiligheidsonderzoeken"
  soort := .wet
  id := some "BWBR0008277"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0008277/2026-12-25"
  staatsblad := [{ jaar := 1996, nummer := "525", link := some "https://zoek.officielebekendmakingen.nl/stb-1996-525.html" }]

end Wetgeving.WetVeiligheidsonderzoeken
