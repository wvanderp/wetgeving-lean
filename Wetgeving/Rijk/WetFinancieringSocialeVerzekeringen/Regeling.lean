import Basis.Regeling

/-! # Wet financiering sociale verzekeringen -/

namespace Wetgeving.WetFinancieringSocialeVerzekeringen

def regeling : Regelingsgegevens where
  naam := "Wet financiering sociale verzekeringen"
  soort := .wet
  id := some "BWBR0017745"
  toestand := some "2026-07-01"
  staatsblad := [{ jaar := 2005, nummer := "36", link := some "https://zoek.officielebekendmakingen.nl/stb-2005-36.html" }]

end Wetgeving.WetFinancieringSocialeVerzekeringen
