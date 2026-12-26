import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Gemeentewet.H04c.Ombudsman
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H05.Samenwerking
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H07.Verkiezing

/-!
# De Wet algemene regels herindeling en de Gemeentewet (art. 19a en 81p)
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

open Wetgeving.Kalender

/-- Waar een vergadering van de raad op deze dag over gaat, voor art. 19a lid 4 onder c Gemeentewet. -/
def vergaderonderwerp (h : Dag) (later : Option Dag) (dag : Dag) : Gemeentewet.Art19a_Onderwerp :=
  if dag = art56_lid3_eersteVergadering h later then .eersteVergadering else .ander

/-- **De raad van een nieuwe gemeente moet voor zijn eerste vergadering bij elkaar komen.** Vergaderen langs elektronische weg kan dan niet, hoe ernstig de
omstandigheden ook zijn; ook niet als art. 19a Gemeentewet straks in werking is. -/
theorem eersteVergadering_nietElektronisch (h : Dag) (later : Option Dag) (v : Gemeentewet.ElektronischeVergadering)
    (hv : vergaderonderwerp h later (art56_lid3_eersteVergadering h later) ∈ v.onderwerpen) : v.voldoet = false := by
  simp only [vergaderonderwerp, ite_true] at hv
  exact Gemeentewet.art19a_nieuweRaad v hv

/-- **Zonder art. 43a zou een nieuwe gemeente in haar eerste jaar geen eigen ombudsman kunnen hebben.** De Gemeentewet wil het besluit een half jaar van
tevoren; dan bestaat de gemeente nog niet. Elk besluit dat aan art. 43a voldoet, is volgens art. 81p te laat. -/
theorem art43a_nodig (j : Nat) (hj : 2 ≤ j) (besluit verzonden : Datum) (h : art43a_geldig ⟨j, 1, 1⟩ besluit verzonden = true) :
    (Gemeentewet.Ombudsmanbesluit.mk ⟨j, 1, 1⟩ verzonden).geldig = false := by
  simp only [art43a_geldig, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := Nat.le_trans h.1.1.1 h.1.2
  have hb := beginJaar_succ (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hb
  have h2 : Datum.nr ⟨j - 1, 7, 1⟩ < Datum.nr ⟨j, 1, 1⟩ := by
    unfold Datum.nr
    simp only [dagenVoorMaand, jaarLengte] at hb ⊢
    have k : ∀ b c s l : Nat, c = b + l → l = 365 + s → b + (181 + s) + (1 - 1) < c + 0 + (1 - 1) := by omega
    refine k _ _ _ _ hb ?_
    split <;> rfl
  have h3 : ¬ verzonden.nr < Datum.nr ⟨j - 1, 7, 1⟩ := Nat.not_lt.2 (Nat.le_trans (Nat.le_of_lt h2) h1)
  simp [Gemeentewet.Ombudsmanbesluit.geldig, h3]

end Wetgeving.WetAlgemeneRegelsHerindeling
