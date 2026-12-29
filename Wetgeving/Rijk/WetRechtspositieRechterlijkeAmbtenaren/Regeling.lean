import Basis.Regeling

/-! # Wet rechtspositie rechterlijke ambtenaren -/

namespace Wetgeving.WetRechtspositieRechterlijkeAmbtenaren

def regeling : Regelingsgegevens where
  naam := "Wet rechtspositie rechterlijke ambtenaren"
  soort := .wet
  id := some "BWBR0008365"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 1996, nummer := "590", link := some "https://zoek.officielebekendmakingen.nl/stb-1996-590.html" }]

end Wetgeving.WetRechtspositieRechterlijkeAmbtenaren
