import Basis.Regeling
import Wetgeving.Rijk.Comptabiliteitswet2016.H01.Begrippen
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Agentschappen
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Begrotingsfonds
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Kalender
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Samenstelling
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Stelsel
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Verantwoording
import Wetgeving.Rijk.Comptabiliteitswet2016.H03.Normen
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Financien
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Rechtshandelingen
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Subsidieregelingen
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Verantwoordelijkheden
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Voorhang
import Wetgeving.Rijk.Comptabiliteitswet2016.H05.Schatkistbankieren
import Wetgeving.Rijk.Comptabiliteitswet2016.H06.Toezicht
import Wetgeving.Rijk.Comptabiliteitswet2016.H07.BuitenHetRijk
import Wetgeving.Rijk.Comptabiliteitswet2016.H07.Onderzoek
import Wetgeving.Rijk.Comptabiliteitswet2016.H07.Openbaarheid
import Wetgeving.Rijk.Comptabiliteitswet2016.H07.Rekenkamer
import Wetgeving.Rijk.Comptabiliteitswet2016.H08.Noodwetgeving
import Wetgeving.Rijk.Comptabiliteitswet2016.H10.Overgangsrecht
import Wetgeving.Rijk.Comptabiliteitswet2016.Samenhang.Grondwet
import Wetgeving.Rijk.Comptabiliteitswet2016.Samenhang.Rekenkamers
import Wetgeving.Rijk.Comptabiliteitswet2016.Scenarios.StaatRedtEenBank
import Wetgeving.Rijk.Comptabiliteitswet2016.Scenarios.SubsidieZonderGrondslag

/-! # Comptabiliteitswet 2016 -/

namespace Wetgeving.Comptabiliteitswet2016

def regeling : Regelingsgegevens where
  naam := "Comptabiliteitswet 2016"
  soort := .wet
  id := some "BWBR0039429"
  toestand := some "2026-06-04"
  staatsblad := [{ jaar := 2017, nummer := "139", link := some "https://zoek.officielebekendmakingen.nl/stb-2017-139.html" }]

end Wetgeving.Comptabiliteitswet2016
