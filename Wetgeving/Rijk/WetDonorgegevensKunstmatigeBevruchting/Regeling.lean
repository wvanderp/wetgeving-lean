import Basis.Regeling

/-! # Wet donorgegevens kunstmatige bevruchting -/

namespace Wetgeving.WetDonorgegevensKunstmatigeBevruchting

def regeling : Regelingsgegevens where
  naam := "Wet donorgegevens kunstmatige bevruchting"
  soort := .wet
  id := some "BWBR0013642"
  toestand := some "2025-07-05"
  staatsblad := [{ jaar := 2002, nummer := "240", link := some "https://zoek.officielebekendmakingen.nl/stb-2002-240.html" }]

end Wetgeving.WetDonorgegevensKunstmatigeBevruchting
