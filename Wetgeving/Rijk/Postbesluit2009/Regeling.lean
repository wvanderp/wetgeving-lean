import Basis.Regeling
import Wetgeving.Rijk.Postbesluit2009.H01.Poststukken
import Wetgeving.Rijk.Postbesluit2009.H02.Afmetingen
import Wetgeving.Rijk.Postbesluit2009.H03.Bezorging
import Wetgeving.Rijk.Postbesluit2009.H03.Porten

/-! # Postbesluit 2009 -/

namespace Wetgeving.Postbesluit2009

def regeling : Regelingsgegevens where
  naam := "Postbesluit 2009"
  soort := .amvb
  id := some "BWBR0025577"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0025577/2026-07-01"
  staatsblad := [{ jaar := 2009, nummer := "157", link := some "https://zoek.officielebekendmakingen.nl/stb-2009-157.html" }]

end Wetgeving.Postbesluit2009
