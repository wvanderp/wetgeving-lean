import Basis.Regeling
import Wetgeving.Rijk.Alcoholbesluit.H03.ZedelijkGedrag

/-! # Alcoholbesluit -/

namespace Wetgeving.Alcoholbesluit

def regeling : Regelingsgegevens where
  naam := "Alcoholbesluit"
  soort := .amvb
  id := some "BWBR0045211"
  toestand := some "2026-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0045211/2026-01-01"
  staatsblad := [{ jaar := 2021, nummer := "268", link := some "https://zoek.officielebekendmakingen.nl/stb-2021-268.html" }]

end Wetgeving.Alcoholbesluit
