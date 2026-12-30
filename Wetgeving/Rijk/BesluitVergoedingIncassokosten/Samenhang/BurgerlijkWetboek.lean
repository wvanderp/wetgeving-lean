import Wetgeving.Rijk.BesluitVergoedingIncassokosten.H01.Vergoeding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Incassokosten

/-!
# Samenhang: het besluit en art. 6:96 BW

Het Burgerlijk Wetboek zegt óf er incassokosten verschuldigd zijn, het besluit hoeveel.
-/

namespace Wetgeving.BesluitVergoedingIncassokosten

open BurgerlijkWetboek

/-- De incassokosten van een vordering uit overeenkomst, in centen. -/
def incassokosten (consument handelsovereenkomst inVerzuim redelijk : Bool) (aanmaning : Option Aanmaning) (betaaldOp : Option Dag) (bedongen : Option Nat)
    (hoofdsom : Nat) (d : Dag) : Nat :=
  if art6_96_kostenVerschuldigd consument inVerzuim redelijk aanmaning betaaldOp d
  then art6_96_hoogte consument handelsovereenkomst (art2_vergoeding hoofdsom) bedongen else 0

/-- **Een beding in de kleine letters helpt niet tegen een consument.** Hij betaalt nooit meer dan het besluit, dus nooit meer dan € 6.775. -/
theorem incassokosten_consument (h v r : Bool) (a : Option Aanmaning) (p : Option Dag) (b : Option Nat) (s : Nat) (d : Dag) :
    incassokosten true h v r a p b s d ≤ art2_vergoeding s ∧ art2_vergoeding s ≤ 677500 := by
  refine ⟨?_, art2_hoogstens s⟩
  unfold incassokosten
  generalize art2_vergoeding s = w
  split
  · exact (art6_96_grenzen h _ b).1
  · exact Nat.zero_le _

private theorem hoogte_handel (v : Nat) (h : 4000 ≤ v) : art6_96_hoogte false true v none = v ∧ art6_96_hoogte false true v (some 1000) = 4000 := by
  have e1 : art6_96_hoogte false true v none = max v 4000 := by simp [art6_96_hoogte]
  have e2 : art6_96_hoogte false true v (some 1000) = max 1000 4000 := by simp [art6_96_hoogte]
  exact ⟨e1.trans (Nat.max_eq_left h), e2.trans (by decide +kernel)⟩

/-- **Het minimum van € 40 staat in beide regelingen.** Bij een handelsovereenkomst voegt lid 4 van het BW dus alleen iets toe als partijen een lager
bedrag afspraken. -/
theorem minimum_gelijk (s : Nat) : art6_96_hoogte false true (art2_vergoeding s) none = art2_vergoeding s ∧
    art6_96_hoogte false true (art2_vergoeding s) (some 1000) = 4000 := hoogte_handel _ (art2_minstens s)

/-- **De eerste gemiste termijn kost € 40, de volgende € 20, en na een half jaar rust weer € 40.** Art. 6:96 lid 8 BW zegt welke eerdere aanmaningen tellen, art. 2a het bedrag. -/
theorem termijnen_naHalfJaar : let kosten (op : Datum) := art2a_lid1_vergoeding (art6_96_lid8_eerdere [⟨Datum.nr ⟨2026, 1, 10⟩, true⟩] op.nr)
    kosten ⟨2026, 1, 10⟩ = 4000 ∧ kosten ⟨2026, 2, 10⟩ = 2000 ∧ kosten ⟨2026, 7, 10⟩ = 2000 ∧ kosten ⟨2026, 7, 11⟩ = 4000 := by decide +kernel

end Wetgeving.BesluitVergoedingIncassokosten
