import Basis.Regeling
import Wetgeving.Rijk.Provinciewet.H01.Begripsbepalingen
import Wetgeving.Rijk.Provinciewet.H01.Provinciebestuur
import Wetgeving.Rijk.Provinciewet.H02.DigitaalVergaderen
import Wetgeving.Rijk.Provinciewet.H02.Samenstelling
import Wetgeving.Rijk.Provinciewet.H02.Vergadering
import Wetgeving.Rijk.Provinciewet.H03.Gedeputeerden
import Wetgeving.Rijk.Provinciewet.H03.Vergadering
import Wetgeving.Rijk.Provinciewet.H04.Commissaris
import Wetgeving.Rijk.Provinciewet.H04a.Rekenkamer
import Wetgeving.Rijk.Provinciewet.H04c.Ombudsman
import Wetgeving.Rijk.Provinciewet.H05.Commissies
import Wetgeving.Rijk.Provinciewet.H05a.Geheimhouding
import Wetgeving.Rijk.Provinciewet.H06.Vergoedingen
import Wetgeving.Rijk.Provinciewet.H07.SecretarisGriffier
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetOrganen
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetStaten
import Wetgeving.Rijk.Provinciewet.Samenhang.Grondwet
import Wetgeving.Rijk.Provinciewet.Samenhang.Kieswet
import Wetgeving.Rijk.Provinciewet.Samenhang.WetOpenOverheid

/-! # Provinciewet -/

namespace Wetgeving.Provinciewet

def regeling : Regelingsgegevens where
  naam := "Provinciewet"
  soort := .wet
  id := some "BWBR0005645"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0005645/2026-07-01"

end Wetgeving.Provinciewet
