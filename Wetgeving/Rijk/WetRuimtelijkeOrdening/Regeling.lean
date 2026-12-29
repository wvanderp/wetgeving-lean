import Basis.Regeling
import Wetgeving.Rijk.WetRuimtelijkeOrdening.H03.Planfiguren
import Wetgeving.Rijk.WetRuimtelijkeOrdening.H06.Afrekening

/-! # Wet ruimtelijke ordening -/

namespace Wetgeving.WetRuimtelijkeOrdening

def regeling : Regelingsgegevens where
  naam := "Wet ruimtelijke ordening"
  soort := .wet
  id := some "BWBR0020449"
  vervallen := some "2024-01-01"
  toestand := some "2021-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0020449/2023-12-31"
  staatsblad := [{ jaar := 2006, nummer := "566", link := some "https://zoek.officielebekendmakingen.nl/stb-2006-566.html" }]

end Wetgeving.WetRuimtelijkeOrdening
