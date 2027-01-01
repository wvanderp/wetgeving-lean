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
import Wetgeving.Rijk.Provinciewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.Provinciewet.H08.Indeplaatsstelling
import Wetgeving.Rijk.Provinciewet.H09.Onderzoek
import Wetgeving.Rijk.Provinciewet.H09.Staten
import Wetgeving.Rijk.Provinciewet.H10.GedeputeerdeStaten
import Wetgeving.Rijk.Provinciewet.H10.Geschillen
import Wetgeving.Rijk.Provinciewet.H11.Commissaris
import Wetgeving.Rijk.Provinciewet.H11a.Rekenkameronderzoek
import Wetgeving.Rijk.Provinciewet.H12.Informatie
import Wetgeving.Rijk.Provinciewet.H13.Begroting
import Wetgeving.Rijk.Provinciewet.H13.Jaarrekening
import Wetgeving.Rijk.Provinciewet.H14.Controle
import Wetgeving.Rijk.Provinciewet.H15.Heffing
import Wetgeving.Rijk.Provinciewet.H15.Invordering
import Wetgeving.Rijk.Provinciewet.H15.Opcenten
import Wetgeving.Rijk.Provinciewet.H15.Opcenten2026
import Wetgeving.Rijk.Provinciewet.H15.Verordening
import Wetgeving.Rijk.Provinciewet.H17.Goedkeuring
import Wetgeving.Rijk.Provinciewet.H18.Vernietiging
import Wetgeving.Rijk.Provinciewet.Overgang.Overgangsrecht
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetBevoegdheden
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetFinancien
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetOrganen
import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetStaten
import Wetgeving.Rijk.Provinciewet.Samenhang.Grondwet
import Wetgeving.Rijk.Provinciewet.Samenhang.Kieswet
import Wetgeving.Rijk.Provinciewet.Samenhang.Rechtsbescherming
import Wetgeving.Rijk.Provinciewet.Samenhang.SpecifiekeUitkering
import Wetgeving.Rijk.Provinciewet.Samenhang.WetOpenOverheid
import Wetgeving.Rijk.Provinciewet.Verwijzingen

/-! # Provinciewet -/

namespace Wetgeving.Provinciewet

def regeling : Regelingsgegevens where
  naam := "Provinciewet"
  soort := .wet
  id := some "BWBR0005645"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0005645/2026-07-01"
  staatsblad := [{ jaar := 1992, nummer := "550", link := some "https://zoek.officielebekendmakingen.nl/stb-1992-550.html" }]

end Wetgeving.Provinciewet
