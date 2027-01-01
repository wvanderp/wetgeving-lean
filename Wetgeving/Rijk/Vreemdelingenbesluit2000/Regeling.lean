import Basis.Regeling
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H01b.Etias
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H03.Nareis
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H03.UitzettingAsielTot2026
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H03.Verblijf
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H04.GeografischGebied
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H04.Identiteitsdocument
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H05.Bewaring
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H06.Ongewenstverklaring
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H08.Aanspraken

/-! # Vreemdelingenbesluit 2000 -/

namespace Wetgeving.Vreemdelingenbesluit2000

def regeling : Regelingsgegevens where
  naam := "Vreemdelingenbesluit 2000"
  soort := .amvb
  id := some "BWBR0011825"
  toestand := some "2027-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0011825/2027-01-01"
  staatsblad := [{ jaar := 2000, nummer := "497", link := some "https://zoek.officielebekendmakingen.nl/stb-2000-497.html" }]

end Wetgeving.Vreemdelingenbesluit2000
