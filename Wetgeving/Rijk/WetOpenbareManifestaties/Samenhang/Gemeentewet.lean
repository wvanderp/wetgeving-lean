import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.WetOpenbareManifestaties.H05.Strafbepaling

/-!
# Wet openbare manifestaties en Gemeentewet: de straf (art. 11 lid 1)
-/

namespace Wetgeving.WetOpenbareManifestaties

/-- De raad mag op overtreding van een verordening een maand hechtenis meer stellen (art. 154 lid 1 Gemeentewet) dan de wet zelf op
een verboden betoging stelt. De boete is even hoog. -/
theorem art11_lichterDanGemeentewet154 :
    art11_straf.hechtenis.map (·.inDagen + WetboekVanStrafrecht.maand 1) =
        Gemeentewet.art154_lid1_maximum.hechtenis.map (·.inDagen) ∧
      art11_straf.geldboete = Gemeentewet.art154_lid1_maximum.geldboete := by decide

end Wetgeving.WetOpenbareManifestaties
