import Basis.Regeling

/-! # Rijkswet goedkeuring en bekendmaking verdragen -/

namespace Wetgeving.RijkswetGoedkeuringVerdragen

def regeling : Regelingsgegevens where
  naam := "Rijkswet goedkeuring en bekendmaking verdragen"
  soort := .wet
  id := some "BWBR0006799"
  toestand := some "2026-07-01"
  staatsblad := [{ jaar := 1994, nummer := "542", link := some "https://zoek.officielebekendmakingen.nl/stb-1994-542.html" }]

end Wetgeving.RijkswetGoedkeuringVerdragen
