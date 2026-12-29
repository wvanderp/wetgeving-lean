import Basis.Regeling

/-! # Algemene wet gelijke behandeling -/

namespace Wetgeving.AlgemeneWetGelijkeBehandeling

def regeling : Regelingsgegevens where
  naam := "Algemene wet gelijke behandeling"
  soort := .wet
  id := some "BWBR0006502"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 1994, nummer := "230", link := some "https://zoek.officielebekendmakingen.nl/stb-1994-230.html" }]

end Wetgeving.AlgemeneWetGelijkeBehandeling
