import Basis.Regeling

/-! # Wet educatie en beroepsonderwijs -/

namespace Wetgeving.WetEducatieEnBeroepsonderwijs

def regeling : Regelingsgegevens where
  naam := "Wet educatie en beroepsonderwijs"
  soort := .wet
  id := some "BWBR0007625"
  toestand := some "2026-12-11"
  staatsblad := [{ jaar := 1995, nummer := "501", link := some "https://zoek.officielebekendmakingen.nl/stb-1995-501.html" }]

end Wetgeving.WetEducatieEnBeroepsonderwijs
