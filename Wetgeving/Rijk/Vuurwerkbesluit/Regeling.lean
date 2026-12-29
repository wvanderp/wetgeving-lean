import Basis.Regeling
import Wetgeving.Rijk.Vuurwerkbesluit.H01.Begrippen
import Wetgeving.Rijk.Vuurwerkbesluit.H01A.Categorie
import Wetgeving.Rijk.Vuurwerkbesluit.H01A.Registratienummer
import Wetgeving.Rijk.Vuurwerkbesluit.H02.Aanduiding
import Wetgeving.Rijk.Vuurwerkbesluit.H02.Consumentenvuurwerk
import Wetgeving.Rijk.Vuurwerkbesluit.H02.Ontheffing
import Wetgeving.Rijk.Vuurwerkbesluit.Samenhang.FluitEnWhirl2026
import Wetgeving.Rijk.Vuurwerkbesluit.Samenhang.Vuurwerkverbod
import Wetgeving.Rijk.Vuurwerkbesluit.Scenarios.DoosCrazyPyroBox
import Wetgeving.Rijk.Vuurwerkbesluit.Verwijzingen

/-! # Vuurwerkbesluit -/

namespace Wetgeving.Vuurwerkbesluit

def regeling : Regelingsgegevens where
  naam := "Vuurwerkbesluit"
  soort := .amvb
  id := some "BWBR0013360"
  toestand := some "2026-08-01"
  bron := some "https://wetten.overheid.nl/BWBR0013360/2026-08-01"
  staatsblad := [{ jaar := 2002, nummer := "33", link := some "https://zoek.officielebekendmakingen.nl/stb-2002-33.html" }]

end Wetgeving.Vuurwerkbesluit
