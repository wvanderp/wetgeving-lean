import Basis.Regeling
import Wetgeving.Rijk.Gemeentewet.H01.Begripsbepalingen
import Wetgeving.Rijk.Gemeentewet.H01.Gemeentebestuur
import Wetgeving.Rijk.Gemeentewet.H02.Samenstelling
import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Gemeentewet.H03.College
import Wetgeving.Rijk.Gemeentewet.H03.Vergadering
import Wetgeving.Rijk.Gemeentewet.H03.Wethouders
import Wetgeving.Rijk.Gemeentewet.H04.Burgemeester
import Wetgeving.Rijk.Gemeentewet.H04a.Rekenkamer
import Wetgeving.Rijk.Gemeentewet.H04c.Ombudsman
import Wetgeving.Rijk.Gemeentewet.H05.Commissies
import Wetgeving.Rijk.Gemeentewet.H05a.Geheimhouding
import Wetgeving.Rijk.Gemeentewet.H06.Vergoedingen
import Wetgeving.Rijk.Gemeentewet.H07.SecretarisGriffier
import Wetgeving.Rijk.Gemeentewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.Gemeentewet.H08.Indeplaatsstelling
import Wetgeving.Rijk.Gemeentewet.H08.Verhouding
import Wetgeving.Rijk.Gemeentewet.H09.Bekendmaking2020
import Wetgeving.Rijk.Gemeentewet.H09.Onderzoek
import Wetgeving.Rijk.Gemeentewet.H09.OverlastBoete
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Gemeentewet.H09.Voorstel
import Wetgeving.Rijk.Gemeentewet.H10.College
import Wetgeving.Rijk.Gemeentewet.H10.Uitoefening
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester
import Wetgeving.Rijk.Gemeentewet.H11.OpenbareOrde
import Wetgeving.Rijk.Gemeentewet.H11.Samenhang
import Wetgeving.Rijk.Gemeentewet.H11a.Rekenkameronderzoek
import Wetgeving.Rijk.Gemeentewet.H12.Informatie
import Wetgeving.Rijk.Gemeentewet.H13.Begroting
import Wetgeving.Rijk.Gemeentewet.H13.Jaarrekening
import Wetgeving.Rijk.Gemeentewet.H14.Controle
import Wetgeving.Rijk.Gemeentewet.H15.AndereBelastingen
import Wetgeving.Rijk.Gemeentewet.H15.Belastingen
import Wetgeving.Rijk.Gemeentewet.H15.Heffing
import Wetgeving.Rijk.Gemeentewet.H15.Invordering
import Wetgeving.Rijk.Gemeentewet.H15.OnroerendeZaakbelastingen
import Wetgeving.Rijk.Gemeentewet.H15.Parkeernaheffing
import Wetgeving.Rijk.Gemeentewet.H15.Verordening
import Wetgeving.Rijk.Gemeentewet.H16.Goedkeuring
import Wetgeving.Rijk.Gemeentewet.H17.Vernietiging
import Wetgeving.Rijk.Gemeentewet.Overgang.Overgangsrecht
import Wetgeving.Rijk.Gemeentewet.Samenhang.Administratieplicht
import Wetgeving.Rijk.Gemeentewet.Samenhang.Basisregistratie
import Wetgeving.Rijk.Gemeentewet.Samenhang.Grondwet
import Wetgeving.Rijk.Gemeentewet.Samenhang.Omgevingswet
import Wetgeving.Rijk.Gemeentewet.Samenhang.Raadszetel
import Wetgeving.Rijk.Gemeentewet.Samenhang.Rechtsvordering
import Wetgeving.Rijk.Gemeentewet.Samenhang.SpecifiekeUitkering
import Wetgeving.Rijk.Gemeentewet.Scenarios.VeroordeeldeWilInDeRaad
import Wetgeving.Rijk.Gemeentewet.Verwijzingen

/-! # Gemeentewet -/

namespace Wetgeving.Gemeentewet

def regeling : Regelingsgegevens where
  naam := "Gemeentewet"
  soort := .wet
  id := some "BWBR0005416"
  toestand := some "2026-10-01"
  bron := some "https://wetten.overheid.nl/BWBR0005416/2026-10-01"
  staatsblad := [{ jaar := 1992, nummer := "96", link := some "https://zoek.officielebekendmakingen.nl/stb-1992-96.html" }]

end Wetgeving.Gemeentewet
