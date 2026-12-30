import Basis.Regeling

/-! # Besluit boedelregister -/

namespace Wetgeving.BesluitBoedelregister

def regeling : Regelingsgegevens where
  naam := "Besluit boedelregister"
  soort := .amvb
  id := some "BWBR0014438"
  toestand := some "2015-08-17"
  staatsblad := [{ jaar := 2002, nummer := "608", link := some "https://zoek.officielebekendmakingen.nl/stb-2002-608.html" }]

end Wetgeving.BesluitBoedelregister
