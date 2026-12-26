import Wetgeving.Rijk.Vreemdelingenwet2000.H04.GeografischGebied

/-!
# Vreemdelingenbesluit 2000, art. 4.51a en 4.51b: leven in een toegewezen gebied

Bron: BWBR0011825, toestand 17 december 2026 (Stb. 2026, 128). <https://wetten.overheid.nl/BWBR0011825/2026-12-17>

De toewijzing zelf staat in art. 55.0a van de Vreemdelingenwet 2000.
-/

namespace Wetgeving.Vreemdelingenbesluit2000

open Vreemdelingenwet2000 (Gebiedstoewijzing)

/-- Waarom een vreemdeling het gebied tijdelijk wil verlaten. -/
@[artikel "4.51a" 1, artikel "4.51a" 3]
inductive Verlofreden where
  /-- Lid 1: een dringende en ernstige familiale reden. -/
  | familie (naarBehorenGemotiveerd : Bool)
  /-- Lid 1: een noodzakelijke medische behandeling. -/
  | behandeling (beschikbaarInGebied : Bool)
  /-- Lid 3: een afspraak bij een autoriteit of rechter waar hij zelf bij moet zijn. -/
  | autoriteitOfRechter
  | anders
  deriving DecidableEq, Repr

/-- Hoe het met de toestemming zit. -/
inductive Toestemming where
  /-- Vooraf melden is genoeg. -/
  | nietNodig
  /-- De minister moet haar geven. -/
  | moet
  /-- De minister beoordeelt het geval zelf (lid 2). -/
  | beoordeling
  deriving DecidableEq, Repr

/-- Art. 4.51a lid 1–3. -/
@[artikel "4.51a" 1, artikel "4.51a" 2, artikel "4.51a" 3]
def art4_51a_toestemming : Verlofreden → Toestemming
  | .autoriteitOfRechter => .nietNodig
  | .familie true | .behandeling false => .moet
  | _ => .beoordeling

/-- Art. 4.51b lid 3: blijkt dat de vreemdeling in het gebied zijn opvangrechten of procedurele waarborgen niet echt kon gebruiken, dan geldt de toewijzing niet meer. -/
@[artikel "4.51b" 1, artikel "4.51b" 3]
def toewijzingGeldt (t : Gebiedstoewijzing) (zonderToegangTotRechten : Bool) : Bool := t.bindt && !zonderToegangTotRechten

/-- De vreemdeling mag weg uit het gebied. `verleend`: de minister heeft toestemming gegeven. -/
@[artikel "4.51a"]
def magVerlaten (t : Gebiedstoewijzing) (zonderToegangTotRechten : Bool) (r : Verlofreden) (verleend : Bool) : Bool :=
  !toewijzingGeldt t zonderToegangTotRechten || art4_51a_toestemming r == .nietNodig || verleend

/-- **Naar de rechter gaan kan altijd**, ook als de minister nee zegt. -/
theorem magVerlaten_rechter (t : Gebiedstoewijzing) (z v : Bool) : magVerlaten t z .autoriteitOfRechter v = true := by
  simp [magVerlaten, art4_51a_toestemming]

/-- **Zonder opvang of rechtsbijstand in het gebied houdt de toewijzing vanzelf op.** Toestemming is dan niet meer nodig. -/
theorem magVerlaten_zonderRechten (t : Gebiedstoewijzing) (r : Verlofreden) (v : Bool) : magVerlaten t true r v = true := by
  simp [magVerlaten, toewijzingGeldt]

/-- Is een behandeling in het gebied zelf te krijgen, dan hoeft de minister geen toestemming te geven. -/
theorem art4_51a_behandeling : art4_51a_toestemming (.behandeling true) = .beoordeling ∧ art4_51a_toestemming (.behandeling false) = .moet := ⟨rfl, rfl⟩

end Wetgeving.Vreemdelingenbesluit2000
