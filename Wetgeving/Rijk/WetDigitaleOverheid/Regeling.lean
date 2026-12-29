import Basis.Regeling

/-! # Wet digitale overheid -/

namespace Wetgeving.WetDigitaleOverheid

def regeling : Regelingsgegevens where
  naam := "Wet digitale overheid"
  soort := .wet
  id := some "BWBR0048156"
  toestand := some "2025-11-11"
  staatsblad := [{ jaar := 2023, nummer := "158", link := some "https://zoek.officielebekendmakingen.nl/stb-2023-158.html" }]

end Wetgeving.WetDigitaleOverheid
