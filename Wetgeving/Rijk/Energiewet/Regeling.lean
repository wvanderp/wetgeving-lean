import Basis.Regeling
import Wetgeving.Rijk.Energiewet.H02.Handelsverbod

/-! # Energiewet -/

namespace Wetgeving.Energiewet

def regeling : Regelingsgegevens where
  naam := "Energiewet"
  soort := .wet
  id := some "BWBR0050714"
  toestand := some "2026-07-01"
  staatsblad := [{ jaar := 2025, nummer := "12", link := some "https://zoek.officielebekendmakingen.nl/stb-2025-12.html" }]

end Wetgeving.Energiewet
