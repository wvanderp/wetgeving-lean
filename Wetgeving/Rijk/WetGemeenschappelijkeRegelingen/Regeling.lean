import Basis.Regeling
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bekendmaking
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bestuur
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bevoegdheden
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Commissies
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Financien
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Indeplaatsstelling
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Inhoud
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Toezicht
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Treffen
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Verantwoording
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vergadering
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vernietiging
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H08.AndereDeelnemers
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H10.Verplicht
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H11a.Caribisch
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H12.Slot
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.Samenhang.FinancieleVerhoudingswet
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.Samenhang.Gemeentewet
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.Samenhang.Grondwet
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.Samenhang.Provinciewet
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.Samenhang.Rechtsbescherming
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.Samenhang.Waterschapswet
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.Scenarios.RecreatieschapVoornePutten
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.Verwijzingen

/-! # Wet gemeenschappelijke regelingen -/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

def regeling : Regelingsgegevens where
  naam := "Wet gemeenschappelijke regelingen"
  soort := .wet
  id := some "BWBR0003740"
  toestand := some "2025-02-12"
  bron := some "https://wetten.overheid.nl/BWBR0003740/2025-02-12"
  staatsblad := [{ jaar := 1984, nummer := "667", link := some "https://zoek.officielebekendmakingen.nl/stb-1984-667.html" }]

end Wetgeving.WetGemeenschappelijkeRegelingen
