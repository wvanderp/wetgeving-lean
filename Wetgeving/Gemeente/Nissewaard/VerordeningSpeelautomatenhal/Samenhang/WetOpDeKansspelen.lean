import Wetgeving.Gemeente.Nissewaard.VerordeningSpeelautomatenhal.H01.Speelautomatenhal

/-!
# Verordening speelautomatenhal en Wet op de kansspelen: het aantal automaten (art. 6 lid 3)
-/

namespace Wetgeving.VerordeningSpeelautomatenhal

/-- Art. 30c lid 2 Wok laat het aantal voor een hal over aan de verordening. Met art. 6 lid 3 komt dat op 230: de 231e automaat mag
niet. Mag de hal zelf niet worden gehouden, dan is er voor geen enkele automaat vergunning. -/
theorem art6_lid3_vultWokIn (n : Nat) :
    (art6_lid3_aantalToegestaan n = true ↔
      n ≤ WetOpDeKansspelen.art30c_lid2_aantal art6_lid3_maximum (.speelautomatenhal true)) ∧
    WetOpDeKansspelen.art30c_lid2_aantal art6_lid3_maximum (.speelautomatenhal true) = 230 ∧
    WetOpDeKansspelen.art30c_lid2_aantal art6_lid3_maximum (.speelautomatenhal false) = 0 := by
  refine ⟨?_, by decide, by decide⟩
  simp [art6_lid3_aantalToegestaan, WetOpDeKansspelen.art30c_lid2_aantal, WetOpDeKansspelen.art30c_lid1_verleenbaar]

end Wetgeving.VerordeningSpeelautomatenhal
