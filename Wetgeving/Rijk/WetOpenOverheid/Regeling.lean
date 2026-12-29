import Basis.Regeling
import Wetgeving.Rijk.WetOpenOverheid.H02.Reikwijdte
import Wetgeving.Rijk.WetOpenOverheid.H03.Actief
import Wetgeving.Rijk.WetOpenOverheid.H04.Termijn
import Wetgeving.Rijk.WetOpenOverheid.H04.Verzoek
import Wetgeving.Rijk.WetOpenOverheid.H05.EigenVerstrekking
import Wetgeving.Rijk.WetOpenOverheid.H05.Openbaarheid
import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen
import Wetgeving.Rijk.WetOpenOverheid.H07.Adviescollege
import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage
import Wetgeving.Rijk.WetOpenOverheid.Samenhang.Grondwet
import Wetgeving.Rijk.WetOpenOverheid.Scenarios.VraagtUitstootVanFabriek
import Wetgeving.Rijk.WetOpenOverheid.Verwijzingen

/-! # Wet open overheid -/

namespace Wetgeving.WetOpenOverheid

def regeling : Regelingsgegevens where
  naam := "Wet open overheid"
  soort := .wet
  id := some "BWBR0045754"
  toestand := some "2026-08-15"
  bron := some "https://wetten.overheid.nl/BWBR0045754/2026-08-15"
  staatsblad := [{ jaar := 2021, nummer := "499", link := some "https://zoek.officielebekendmakingen.nl/stb-2021-499.html" }]

end Wetgeving.WetOpenOverheid
