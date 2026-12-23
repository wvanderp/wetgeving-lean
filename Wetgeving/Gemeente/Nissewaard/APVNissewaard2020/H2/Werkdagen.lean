import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Meldingen een aantal werkdagen vooraf (2:10 lid 4, 2:25 lid 2 onder g, 2:3 lid 4)

De APV definieert "werkdag" niet. **Interpretatie:** werkdagen zijn de dagen die volgens art. 3 van
de Algemene termijnenwet meetellen, dus geen zaterdag, zondag, algemeen erkende feestdag of
gelijkgestelde dag. De dagen komen uit de echte kalender (`Basis/Kalender`).
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving

/-- De `n`-de werkdag vóór dag `d`; de dag `d` zelf telt niet mee. -/
def werkdagenVooraf (d : Dag) : Nat → Option Dag
  | 0 => some d
  | n + 1 => (AlgemeneTermijnenwet.vorigeWerkdag d).bind (werkdagenVooraf · n)

/-- Een melding op dag `melding` is ten minste `n` werkdagen voor dag `d` gedaan. -/
def meldingVooraf (n : Nat) (d : Dag) (melding : Option Dag) : Bool :=
  match melding, werkdagenVooraf d n with
  | some m, some grens => decide (m ≤ grens)
  | _, _ => false

/-- De vorige werkdag ligt echt eerder (dag 0 is nieuwjaarsdag en zelf geen werkdag). -/
theorem vorigeWerkdag_eerder (d e : Dag) (h : AlgemeneTermijnenwet.vorigeWerkdag d = some e) :
    e < d := by
  unfold AlgemeneTermijnenwet.vorigeWerkdag at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm
  cases d with
  | zero =>
    have h0 : AlgemeneTermijnenwet.teltMee 0 = false := by decide +kernel
    simp only [Nat.zero_sub] at hp
    rw [h0] at hp; cases hp
  | succ d => exact Nat.lt_succ_of_le (by simp only [Nat.succ_sub_one]; exact Nat.sub_le _ _)

/-- `n` werkdagen vooraf is ten minste `n` kalenderdagen vooraf. -/
theorem werkdagenVooraf_le : ∀ (n : Nat) (d e : Dag), werkdagenVooraf d n = some e → e + n ≤ d
  | 0, d, e, h => by simp only [werkdagenVooraf, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | n + 1, d, e, h => by
    unfold werkdagenVooraf at h
    obtain ⟨f, hf, he⟩ := Option.bind_eq_some_iff.1 h
    have h1 := vorigeWerkdag_eerder d f hf
    have h2 := werkdagenVooraf_le n f e he
    exact Nat.le_trans (Nat.succ_le_succ h2) h1

/-- Zonder melding is er nooit tijdig gemeld. -/
theorem meldingVooraf_geen (n : Nat) (d : Dag) : meldingVooraf n d none = false := rfl

/-- Vijf werkdagen voor vrijdag 9 februari 2024 is vrijdag 2 februari. Voor dinsdag 2 april 2024 is
het vrijdag 22 maart: Goede Vrijdag, het weekend en tweede paasdag tellen niet mee. -/
example : werkdagenVooraf (Datum.nr ⟨2024, 2, 9⟩) 5 = some (Datum.nr ⟨2024, 2, 2⟩) ∧
    werkdagenVooraf (Datum.nr ⟨2024, 4, 2⟩) 5 = some (Datum.nr ⟨2024, 3, 22⟩) := by
  decide +kernel

end Wetgeving.APVNissewaard2020.H2
