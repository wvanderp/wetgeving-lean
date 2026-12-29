import Basis.Regeling

/-! # Wet op het BTW-compensatiefonds -/

namespace Wetgeving.WetOpHetBTWCompensatiefonds

def regeling : Regelingsgegevens where
  naam := "Wet op het BTW-compensatiefonds"
  soort := .wet
  id := some "BWBR0013817"
  toestand := some "2023-01-01"
  staatsblad := [{ jaar := 2002, nummer := "399", link := some "https://zoek.officielebekendmakingen.nl/stb-2002-399.html" }]

end Wetgeving.WetOpHetBTWCompensatiefonds
