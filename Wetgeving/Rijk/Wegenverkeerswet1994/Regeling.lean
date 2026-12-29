import Basis.Regeling
import Wetgeving.Rijk.Wegenverkeerswet1994.H01.Begrippen
import Wetgeving.Rijk.Wegenverkeerswet1994.H01ba.Erkenningen
import Wetgeving.Rijk.Wegenverkeerswet1994.H02.Alcohol
import Wetgeving.Rijk.Wegenverkeerswet1994.H02.Verkeersgedrag
import Wetgeving.Rijk.Wegenverkeerswet1994.H10.BoeteErkenningen
import Wetgeving.Rijk.Wegenverkeerswet1994.H11.Aansprakelijkheid
import Wetgeving.Rijk.Wegenverkeerswet1994.H13.Overgangsrecht

/-! # Wegenverkeerswet 1994 -/

namespace Wetgeving.Wegenverkeerswet1994

def regeling : Regelingsgegevens where
  naam := "Wegenverkeerswet 1994"
  soort := .wet
  id := some "BWBR0006622"
  toestand := some "2026-09-01"
  bron := some "https://wetten.overheid.nl/BWBR0006622/2026-09-01"
  staatsblad := [{ jaar := 1994, nummer := "475", link := some "https://zoek.officielebekendmakingen.nl/stb-1994-475.html" }]

end Wetgeving.Wegenverkeerswet1994
