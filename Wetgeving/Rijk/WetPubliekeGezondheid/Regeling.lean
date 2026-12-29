import Basis.Regeling

/-! # Wet publieke gezondheid -/

namespace Wetgeving.WetPubliekeGezondheid

def regeling : Regelingsgegevens where
  naam := "Wet publieke gezondheid"
  soort := .wet
  id := some "BWBR0024705"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 2008, nummer := "460", link := some "https://zoek.officielebekendmakingen.nl/stb-2008-460.html" }]

end Wetgeving.WetPubliekeGezondheid
