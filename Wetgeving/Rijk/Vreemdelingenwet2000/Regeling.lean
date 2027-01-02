import Basis.Regeling
import Wetgeving.Rijk.Vreemdelingenwet2000.H01a.Mvv
import Wetgeving.Rijk.Vreemdelingenwet2000.H01b.Etias
import Wetgeving.Rijk.Vreemdelingenwet2000.H01c.Screening
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Asielvergunning
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Beslistermijn
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.BeslistermijnTot2026
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Overgangsrecht2026
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.TijdelijkeBescherming
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Uitvoering
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf
import Wetgeving.Rijk.Vreemdelingenwet2000.H04.GeografischGebied
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.Asielberoep
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.Bewaring
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.NietTijdig
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.Rechtsmiddelen
import Wetgeving.Rijk.Vreemdelingenwet2000.H08.Biometrie
import Wetgeving.Rijk.Vreemdelingenwet2000.H08.Strafbepaling
import Wetgeving.Rijk.Vreemdelingenwet2000.Samenhang.Grondwet
import Wetgeving.Rijk.Vreemdelingenwet2000.Samenhang.Persoonsgegevens
import Wetgeving.Rijk.Vreemdelingenwet2000.Samenhang.Procedurerecht
import Wetgeving.Rijk.Vreemdelingenwet2000.Samenhang.Strafrecht

/-! # Vreemdelingenwet 2000 -/

namespace Wetgeving.Vreemdelingenwet2000

def regeling : Regelingsgegevens where
  naam := "Vreemdelingenwet 2000"
  soort := .wet
  id := some "BWBR0011823"
  toestand := some "2026-12-17"
  bron := some "https://wetten.overheid.nl/BWBR0011823/2026-12-17"
  staatsblad := [{ jaar := 2000, nummer := "495", link := some "https://zoek.officielebekendmakingen.nl/stb-2000-495.html" }]

end Wetgeving.Vreemdelingenwet2000
