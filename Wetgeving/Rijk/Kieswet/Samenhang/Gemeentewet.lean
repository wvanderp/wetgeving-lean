import Wetgeving.Rijk.Gemeentewet.H02.Samenstelling
import Wetgeving.Rijk.Kieswet.HH.Kandidatenlijst
import Wetgeving.Rijk.Kieswet.HV.Opvolging

/-!
# De gemeenteraad in de Kieswet en de Gemeentewet

De Kieswet heeft eigen regels voor raden met minder dan negentien zetels. Hoeveel zetels een raad heeft, zegt art. 8 Gemeentewet. Wie een
opengevallen plaats niet mag innemen, zegt art. 11 Gemeentewet.
-/

namespace Wetgeving.Kieswet

/-- **De kleine raad is die van een gemeente tot en met 20.000 inwoners.** Daar gelden de afwijkende regels samen: tien
ondersteuningsverklaringen in plaats van twintig (art. H 4), een voorkeurdrempel van de halve kiesdeler (art. P 15 lid 2) en bij opvolging
een zetel die naar een andere lijst kan gaan (art. W 4). -/
theorem kleineRaad_inwoners (inwoners : Nat) :
    let n := Gemeentewet.art8_lid1_raadsleden inwoners
    (art_W4_lid1_andereLijst .gemeenteraad n true = decide (inwoners ≤ 20000)) ∧
    (art_H4_lid1_minimum .gemeenteraad n = 10 ↔ inwoners ≤ 20000) ∧
    (art_P15_drempel .gemeenteraad n = ⟨1, 2, false⟩ ↔ inwoners ≤ 20000) := by
  have h : Gemeentewet.art8_lid1_raadsleden inwoners < 19 ↔ inwoners ≤ 20000 := by
    unfold Gemeentewet.art8_lid1_raadsleden Gemeentewet.art8_lid1_tabel
    simp only [List.find?]
    repeat' split
    all_goals simp_all
    all_goals omega
  intro n
  change n < 19 ↔ _ at h
  refine ⟨by rw [(art_Xa4a_zetelBlijftLeeg n).2.2.2]; exact decide_eq_decide.mpr h, ?_, ?_⟩
  · simp only [art_H4_lid1_minimum]; rw [← h]
    constructor
    · intro hh; split at hh <;> first | assumption | (split at hh <;> simp at hh)
    · intro hh; simp [hh]
  · simp only [art_P15_drempel]; rw [← h]
    by_cases hh : n < 19 <;> simp [hh]

/-- **Een raadslid dat zijn zetel verloor door een verboden handeling, kan hem niet als opvolger terugkrijgen.** Art. W 2 lid 1 onder h
leest art. 11 Gemeentewet; bij de volgende gewone verkiezing is hij weer benoembaar. -/
theorem art_W2_gemeentewet11 (f : Opvolgingsfeiten) (vervallenVerklaard : Bool)
    (h : f.h_nietBenoembaar = !Gemeentewet.art11_benoembaar true vervallenVerklaard) :
    (art_W2_inAanmerking f = true → vervallenVerklaard = false) ∧ Gemeentewet.art11_benoembaar false vervallenVerklaard = true := by
  cases vervallenVerklaard
  · simp [Gemeentewet.art11_benoembaar]
  · simp [Gemeentewet.art11_benoembaar] at h
    simp [art_W2_inAanmerking, h, Gemeentewet.art11_benoembaar]

vereist Gemeentewet art "11" voor art_W2_inAanmerking omdat "lid 1 onder h: niet benoembaar"

end Wetgeving.Kieswet
