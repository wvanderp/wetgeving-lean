import Basis.Regeling
import Wetgeving.Rijk.Huisvestingswet2014.H02.Vergunning

/-! # Huisvestingswet 2014 -/

namespace Wetgeving.Huisvestingswet2014

def regeling : Regelingsgegevens where
  naam := "Huisvestingswet 2014"
  soort := .wet
  id := some "BWBR0035303"
  toestand := some "2026-11-01"
  staatsblad := [{ jaar := 2014, nummer := "248", link := some "https://zoek.officielebekendmakingen.nl/stb-2014-248.html" }]

end Wetgeving.Huisvestingswet2014
