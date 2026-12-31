import Bronnen.CollecteroosterCBF.H01.Rooster2025
import Bronnen.CollecteroosterCBF.H01.Rooster2026
import Bronnen.CollecteroosterCBF.H01.Rooster2027

/-!
# Welke dag is van wie?

De vier roosters samen. De week rond de jaarwisseling van 2025 en die van 2026 staan in geen van beide jaren op de site van het CBF;
over die dagen geeft dit bestand geen antwoord.
-/

namespace Bronnen.CollecteroosterCBF

open Wetgeving

/-- Alle toegewezen weken van 2024 tot en met 2027. -/
def alleWeken : List Week := rooster2024 ++ rooster2025 ++ rooster2026 ++ rooster2027

/-- De periodes waarover een rooster is gelezen. -/
def bereiken : List Looptijd := [bereik2024, bereik2025, bereik2026, bereik2027]

/-- Koppelpunt voor APV 5:13 lid 3 onder b: collecteert de instelling in de week die het CBF aan
haar heeft toegewezen? -/
def toegewezen (instelling : String) (d : Datum) : Bool :=
  alleWeken.any fun w => w.instelling == instelling && w.bevat d

/-- Koppelpunt voor APV 5:13 lid 3 onder c: valt de dag in een collectevrije periode? Buiten de
gelezen roosters geeft dit bestand geen antwoord (`none`). -/
def collectevrij (d : Datum) : Option Bool :=
  if bereiken.any (·.geldtOp d) then some (!alleWeken.any (·.bevat d)) else none

/-- Elke week begint op zondag en de weken staan op volgorde zonder overlap, op één na: het Diabetes Fonds in 2027. -/
theorem alleWeken_zondagZonderOverlap :
    let gewoon := alleWeken.filter (· != ⟨⟨2027, 11, 1⟩, "Diabetes Fonds"⟩)
    gewoon.length + 1 = alleWeken.length ∧ (∀ w ∈ gewoon, Kalender.weekdag w.eersteDag.nr = .zondag) ∧
    (gewoon.zip gewoon.tail).all (fun p => decide (p.1.eersteDag.nr + 7 ≤ p.2.eersteDag.nr)) = true := by
  decide +kernel

/-- **Bevinding: op zondag 7 november 2027 zijn twee instellingen aan de beurt.** Het CBF laat de week van het Diabetes Fonds op maandag
beginnen. -/
theorem diabetesFonds2027_overlap :
    toegewezen "Diabetes Fonds" ⟨2027, 11, 7⟩ = true ∧ toegewezen "Alzheimer Nederland" ⟨2027, 11, 7⟩ = true ∧
    toegewezen "Diabetes Fonds" ⟨2027, 10, 31⟩ = false ∧ collectevrij ⟨2027, 10, 31⟩ = some true := by
  decide +kernel

/-- Op een collectevrije dag heeft geen enkele instelling een toegewezen week: de uitzonderingen
van APV 5:13 lid 3 onder b en onder c gelden nooit op dezelfde dag. -/
theorem collectevrij_nietToegewezen (d : Datum) (i : String) (h : collectevrij d = some true) :
    toegewezen i d = false := by
  unfold collectevrij at h
  split at h
  · simp only [Option.some.injEq, Bool.not_eq_true', List.any_eq_false] at h
    simp only [toegewezen, List.any_eq_false, Bool.and_eq_true, not_and]
    exact fun w hw _ => h w hw
  · exact absurd h (by simp)

/-- Rond de jaarwisseling van 2026 zwijgt het CBF: 26 december staat nog op het rooster van 2026, 3 januari op dat van 2027. -/
theorem collectevrij_jaarwisseling2026 :
    collectevrij ⟨2026, 12, 26⟩ = some true ∧ collectevrij ⟨2026, 12, 27⟩ = none ∧ collectevrij ⟨2027, 1, 2⟩ = none ∧
    collectevrij ⟨2027, 1, 3⟩ = some true := by
  decide +kernel

/-- Op 9 februari 2024 loopt de week van Hartekind; twee dagen later begint een vrije periode. In 2025 staat Hartekind niet meer op het
rooster. -/
theorem hartekind_alleen2024 : toegewezen "Hartekind" ⟨2024, 2, 9⟩ = true ∧ collectevrij ⟨2024, 2, 9⟩ = some false ∧
    collectevrij ⟨2024, 2, 11⟩ = some true ∧
    (rooster2025 ++ rooster2026 ++ rooster2027).all (·.instelling != "Hartekind") = true := by
  decide +kernel

end Bronnen.CollecteroosterCBF
