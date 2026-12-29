import Basis.Regeling

/-! # Arbeidstijdenwet -/

namespace Wetgeving.Arbeidstijdenwet

def regeling : Regelingsgegevens where
  naam := "Arbeidstijdenwet"
  soort := .wet
  id := some "BWBR0007671"
  toestand := some "2025-07-01"
  staatsblad := [{ jaar := 1995, nummer := "598", link := some "https://zoek.officielebekendmakingen.nl/stb-1995-598.html" }]

end Wetgeving.Arbeidstijdenwet
