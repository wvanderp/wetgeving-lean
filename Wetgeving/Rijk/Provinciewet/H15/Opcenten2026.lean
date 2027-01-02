import Wetgeving.Rijk.WetOpDeMotorrijtuigenbelasting1994.H10a.Oldtimer2026

/-!
# Provinciewet, art. 222 lid 4 (2026): opcenten bij het overgangstarief voor oldtimers

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Per 1 januari 2027 zijn dit lid en art. 84a van de Wet op de motorrijtuigenbelasting 1994 vervallen.
-/

namespace Wetgeving.Provinciewet

open WetOpDeMotorrijtuigenbelasting1994 (art84a_lid2_maximum2026)

/-- Art. 222 lid 4 (2026): als hoofdsom en opcenten samen boven het maximum komen, gaan
de opcenten omlaag tot het maximum min de hoofdsom. Bedragen zijn in eurocent. -/
def art222_lid4_opcenten (hoofdsom opcenten maximum : Nat) : Nat :=
  if maximum < hoofdsom + opcenten then maximum - min hoofdsom maximum else opcenten

/-- Bij een hoofdsom van 100 euro beperkt het wettelijke plafond van 158 euro de opcenten tot
58 euro. Is de hoofdsom zelf al 160 euro, dan blijft voor de provincie niets over. -/
theorem art222_lid4_rijkEerst (h o m : Nat) (hm : h ≤ m) :
    h + art222_lid4_opcenten h o m ≤ m ∧
    art222_lid4_opcenten 10000 9000 art84a_lid2_maximum2026 = 5800 ∧
    art222_lid4_opcenten 16000 9000 art84a_lid2_maximum2026 = 0 ∧
    art222_lid4_opcenten 5000 4000 art84a_lid2_maximum2026 = 4000 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  unfold art222_lid4_opcenten
  split <;> omega

end Wetgeving.Provinciewet
