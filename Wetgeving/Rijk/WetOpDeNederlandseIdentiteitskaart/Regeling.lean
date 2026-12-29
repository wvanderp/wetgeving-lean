import Basis.Regeling

/-! # Wet op de Nederlandse identiteitskaart -/

namespace Wetgeving.WetOpDeNederlandseIdentiteitskaart

def regeling : Regelingsgegevens where
  naam := "Wet op de Nederlandse identiteitskaart"
  soort := .wet
  id := some "BWBR0052951"
  toestand := some "2026-10-01"
  staatsblad := [{ jaar := 2026, nummer := "180", link := some "https://zoek.officielebekendmakingen.nl/stb-2026-180.html" }]

end Wetgeving.WetOpDeNederlandseIdentiteitskaart
