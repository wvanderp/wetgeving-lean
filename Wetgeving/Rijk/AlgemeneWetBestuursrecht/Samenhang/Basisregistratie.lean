import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Verzending
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Inschrijving

/-!
# De Algemene wet bestuursrecht en de Wet basisregistratie personen: post van de rechter na een verhuizing

Komt een aangetekende brief van de griffier terug, dan hangt het vervolg af van de dag waarop de geadresseerde op dat adres stond ingeschreven
(art. 8:38 Awb). Welke dag dat is, zegt art. 2.20 lid 3 Wet basisregistratie personen.
-/

namespace Wetgeving.Awb

open WetBasisregistratiePersonen (art2_20_lid3_datum)

/-- Een teruggekomen brief aan het nieuwe adres van iemand die verhuisde en daar bleef wonen. `aangifte`: de dag van ontvangst, en of zij op
tijd was; `none`: het college schreef hem ambtshalve in. -/
@[artikel "8:38" 1]
def Teruggekomen.naVerhuizing (verzonden : Dag) (aangifte : Option (Dag × Bool)) (verhuisd voornemen : Dag) : Teruggekomen where
  verzonden := verzonden
  ingeschrevenOp d := decide (art2_20_lid3_datum aangifte verhuisd voornemen ≤ d)
  -- Het adres klopt al.
  verbeteringMogelijk := false

/-- **Een gewone brief volgt precies als de datum van adreswijziging niet meer dan een week na de verzending ligt.** -/
theorem naVerhuizing_gewoneBrief (v : Dag) (a : Option (Dag × Bool)) (verhuisd voornemen : Dag) :
    (Teruggekomen.naVerhuizing v a verhuisd voornemen).vervolg = .gewoneBrief ↔ art2_20_lid3_datum a verhuisd voornemen ≤ v + 7 := by
  have h : ((List.range (weken 1 + 1)).any fun n => (Teruggekomen.naVerhuizing v a verhuisd voornemen).ingeschrevenOp
      ((Teruggekomen.naVerhuizing v a verhuisd voornemen).verzonden + n)) = true ↔ art2_20_lid3_datum a verhuisd voornemen ≤ v + 7 := by
    simp only [List.any_eq_true, List.mem_range, Teruggekomen.naVerhuizing, decide_eq_true_eq, weken]
    exact ⟨fun ⟨n, hn, hd⟩ => Nat.le_trans hd (Nat.add_le_add_left (by omega) v), fun hd => ⟨7, by omega, hd⟩⟩
  unfold Teruggekomen.vervolg
  split <;> simp_all

/-- **Wie zijn verhuizing te laat doorgeeft, krijgt de brief opnieuw aangetekend; wie het op tijd deed, een gewone.** Beiden wonen er al een
maand als de griffier schrijft. Bij de een telt de dag van de verhuizing, bij de ander pas de dag waarop de gemeente het hoorde. -/
theorem naVerhuizing_teLaat (verhuisd : Dag) (voornemen : Dag) :
    (Teruggekomen.naVerhuizing (verhuisd + 30) (some (verhuisd + 3, true)) verhuisd voornemen).vervolg = .gewoneBrief ∧
    (Teruggekomen.naVerhuizing (verhuisd + 30) (some (verhuisd + 40, false)) verhuisd voornemen).vervolg = .aangetekend false := by
  have anders (t : Teruggekomen) (h : t.vervolg ≠ .gewoneBrief) : t.vervolg = .aangetekend t.verbeteringMogelijk := by
    unfold Teruggekomen.vervolg at *; split <;> simp_all
  refine ⟨(naVerhuizing_gewoneBrief ..).mpr (Nat.le_trans (Nat.le_add_right _ 30) (Nat.le_add_right _ 7)), anders _ fun h => ?_⟩
  exact Nat.not_le.mpr (Nat.add_lt_add_left (by decide : 30 + 7 < 40) verhuisd) ((naVerhuizing_gewoneBrief ..).mp h)

end Wetgeving.Awb
