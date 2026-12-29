import Basis.Regeling
import Wetgeving.Rijk.Handelsregisterwet2007.H02.Inschrijving

/-! # Handelsregisterwet 2007 -/

namespace Wetgeving.Handelsregisterwet2007

def regeling : Regelingsgegevens where
  naam := "Handelsregisterwet 2007"
  soort := .wet
  id := some "BWBR0021777"
  toestand := some "2025-07-16"
  bron := some "https://wetten.overheid.nl/BWBR0021777/2025-07-16"
  staatsblad := [{ jaar := 2007, nummer := "153", link := some "https://zoek.officielebekendmakingen.nl/stb-2007-153.html" }]

end Wetgeving.Handelsregisterwet2007
