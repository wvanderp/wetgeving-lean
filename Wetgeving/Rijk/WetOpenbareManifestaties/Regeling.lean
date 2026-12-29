import Basis.Regeling
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen
import Wetgeving.Rijk.WetOpenbareManifestaties.H02.Bevoegdheden
import Wetgeving.Rijk.WetOpenbareManifestaties.H02.Kennisgeving
import Wetgeving.Rijk.WetOpenbareManifestaties.H03.AnderePlaatsen
import Wetgeving.Rijk.WetOpenbareManifestaties.H04.BijzondereBepalingen
import Wetgeving.Rijk.WetOpenbareManifestaties.H04.Voorziening
import Wetgeving.Rijk.WetOpenbareManifestaties.H05.Strafbepaling
import Wetgeving.Rijk.WetOpenbareManifestaties.Samenhang.Gemeentewet

/-! # Wet openbare manifestaties -/

namespace Wetgeving.WetOpenbareManifestaties

def regeling : Regelingsgegevens where
  naam := "Wet openbare manifestaties"
  soort := .wet
  id := some "BWBR0004318"
  toestand := some "2010-10-10"
  bron := some "https://wetten.overheid.nl/BWBR0004318/2024-02-09"
  staatsblad := [{ jaar := 1988, nummer := "157", link := some "https://zoek.officielebekendmakingen.nl/stb-1988-157.html" }]

end Wetgeving.WetOpenbareManifestaties
