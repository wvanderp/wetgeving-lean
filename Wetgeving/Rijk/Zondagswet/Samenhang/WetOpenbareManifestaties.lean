import Wetgeving.Rijk.WetOpenbareManifestaties.H05.Strafbepaling
import Wetgeving.Rijk.Zondagswet.H01.Slotbepalingen

/-!
# Zondagswet en Wet openbare manifestaties: dezelfde straf (art. 8)
-/

namespace Wetgeving.Zondagswet

/-- De burgemeester voegt de zondagsvoorschriften van art. 3 lid 2 en 5 lid 3 toe aan die van art. 5 lid 1 Wom. Voor de straf maakt het
niet uit welke van de twee iemand schendt: art. 8 en art. 11 Wom stellen dezelfde. -/
theorem art8_zelfdeStrafAlsWom (s : Strafbaar) : art8_straf s = WetOpenbareManifestaties.art11_straf := by
  cases s <;> decide

end Wetgeving.Zondagswet
