import Wetgeving.Rijk.BeschikkingStaatsloterij.H01.Voorschriften
import Wetgeving.Rijk.WetOpDeKansspelen.Titel6.Sancties

/-!
# Scenario: een zestienjarige wint de staatsloterij

Een scholier, geboren op 15 augustus 2009, koopt een staatslot in een winkel die niet naar de leeftijd vraagt. Bij de trekking van
10 juni 2026 valt er een prijs op.

**Mag dit?** Nee. De vergunninghouder moet ervoor zorgen dat minderjarigen niet meedoen, en mag hun geen prijs uitkeren (Beschikking
Staatsloterij, art. 3, voorschrift 15 en 19). Keert hij toch uit, dan overtreedt hij de Wet op de kansspelen (art. 1 lid 2) en kan de
Kansspelautoriteit een boete geven (art. 35a). Een strafbaar feit is dat volgens art. 36 niet. De verboden richten zich tot de loterij, niet tot de scholier.

**Verandert dat als de scholier 18 wordt?** Voorschrift 19 staat uitkeren vanaf 15 augustus 2027 niet meer in de weg. Of de scholier dan
nog recht op de prijs heeft, zeggen deze regels niet. Het deelnemersreglement van de loterij is niet onderzocht.
-/

namespace Wetgeving.WetOpDeKansspelen.Scenarios.MinderjarigeWintDeStaatsloterij

open BeschikkingStaatsloterij (art3_15_magMeedoen art3_19_magUitkeren)

def geboren : Datum := ⟨2009, 8, 15⟩
def trekkingsdag : Datum := ⟨2026, 6, 10⟩

/-- Meedoen en uitkeren mogen niet. Uitkeren mag weer op de achttiende verjaardag, niet een dag eerder. Toch uitkeren is te beboeten, maar
niet strafbaar. -/
theorem uitkomst :
    art3_15_magMeedoen geboren trekkingsdag = false ∧ art3_19_magUitkeren geboren trekkingsdag = false ∧
    art3_19_magUitkeren geboren ⟨2027, 8, 14⟩ = false ∧ art3_19_magUitkeren geboren ⟨2027, 8, 15⟩ = true ∧
    art35a_beboetbaar .vergunningvoorschrift = true ∧ art36_strafbaar .vergunningvoorschrift true = none := by
  decide

end Wetgeving.WetOpDeKansspelen.Scenarios.MinderjarigeWintDeStaatsloterij
