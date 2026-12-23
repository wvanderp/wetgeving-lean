/-!
# Basis: draagt de motivering de beslissing?

Een uitspraak past het recht toe op feiten en op oordelen over open normen ("in redelijkheid",
"spoedeisend"). Lean kan niet nagaan of zo'n oordeel juist is. Wel of de beslissing **volgt** uit de wet en
uit wat de rechter heeft vastgesteld. Wat de rechter niet zegt, blijft open: we lopen alle antwoorden na.

* `draagt`: de beslissing volgt, wat er ook op de open punten had gestaan.
* `onvolledig`: de beslissing volgt bij sommige antwoorden en bij andere niet; er ontbreekt een stap.
* `draagtNiet`: de beslissing volgt bij geen enkel antwoord, of de vaststellingen spreken elkaar tegen.
-/

namespace Wetgeving

/-- Wat een uitspraak over een ja-neepunt vaststelt; `none` als zij er niets over zegt. -/
abbrev Vaststelling := Option Bool

namespace Vaststelling

/-- De antwoorden die de uitspraak openlaat. -/
def opties : Vaststelling → List Bool
  | some b => [b]
  | none => [true, false]

/-- Het antwoord `b` past bij wat de uitspraak zegt. -/
def strookt (v : Vaststelling) (b : Bool) : Prop := v = none ∨ v = some b

theorem mem_opties (v : Vaststelling) (b : Bool) : b ∈ v.opties ↔ v.strookt b := by
  cases v with
  | none => cases b <;> simp [opties, strookt]
  | some c => cases b <;> cases c <;> simp [opties, strookt]

/-- Is een punt vastgesteld, dan past er één antwoord bij. -/
theorem strookt_some (b c : Bool) : Vaststelling.strookt (some b) c ↔ c = b := by
  cases b <;> cases c <;> simp [strookt]

end Vaststelling

inductive Draagkracht where
  | draagt | onvolledig | draagtNiet
  deriving DecidableEq, Repr

/-- Toets een beslissing aan alle aanvullingen die de motivering openlaat. -/
def draagkracht {α : Type} (aanvullingen : List α) (volgt : α → Bool) : Draagkracht :=
  if aanvullingen.isEmpty then .draagtNiet
  else if aanvullingen.all volgt then .draagt
  else if aanvullingen.any volgt then .onvolledig
  else .draagtNiet

/-- Draagt de motivering de beslissing, dan volgt die bij elke aanvulling. -/
theorem draagkracht_draagt {α : Type} {l : List α} {volgt : α → Bool}
    (h : draagkracht l volgt = .draagt) : ∀ a ∈ l, volgt a = true := by
  unfold draagkracht at h
  split at h
  · cases h
  · split at h
    · rename_i h'; exact List.all_eq_true.mp h'
    · split at h <;> cases h

end Wetgeving
