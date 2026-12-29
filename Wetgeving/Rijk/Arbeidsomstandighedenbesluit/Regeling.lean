import Basis.Regeling

/-! # Arbeidsomstandighedenbesluit -/

namespace Wetgeving.Arbeidsomstandighedenbesluit

def regeling : Regelingsgegevens where
  naam := "Arbeidsomstandighedenbesluit"
  soort := .amvb
  id := some "BWBR0008498"
  toestand := some "2026-08-01"
  staatsblad := [{ jaar := 1997, nummer := "60", link := some "https://zoek.officielebekendmakingen.nl/stb-1997-60.html" }]

end Wetgeving.Arbeidsomstandighedenbesluit
