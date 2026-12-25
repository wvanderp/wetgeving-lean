import Wetgeving.Rijk.BeschikkingStaatsloterij.H01.Voorschriften
import Wetgeving.Rijk.WetOpDeKansspelen.Titel2.Staatsloterij

/-!
# Samenhang: de geldstromen van de staatsloterij

De wet eist minstens 60% aan prijzen en laat de rest na kosten naar de Staat gaan. De vergunning eist daarvan minstens 15%.
-/

namespace Wetgeving.BeschikkingStaatsloterij

open WetOpDeKansspelen (Loterij art8_lid2_staatsloterij art9_lid2_afdracht)

/-- **Er blijft hooguit een kwart van de inleg over voor de kosten.** Wet en vergunning samen verdelen de rest over prijzen en Staat. -/
theorem kosten_hooguitKwart (l : Loterij) (kosten : Nat) (hi : 0 < l.inleg) (hp : art8_lid2_staatsloterij l = true)
    (ha : art3_13_genoegAfgedragen l.inleg (art9_lid2_afdracht l kosten) = true) : 100 * kosten ≤ 25 * l.inleg := by
  simp only [art8_lid2_staatsloterij, Bool.and_eq_true, decide_eq_true_eq] at hp
  have ha := of_decide_eq_true ha
  simp only [art9_lid2_afdracht] at ha
  omega

end Wetgeving.BeschikkingStaatsloterij
