import Basis.Looptijd
import Basis.Verwijzing

/-!
# Postregeling 2009, art. 3: de drukke weken in december

Bron: BWBR0025578, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0025578/2026-07-01>
-/

namespace Wetgeving.Postregeling2009

/-- Art. 3 lid 2: mag de verlener deze periode aanwijzen? "een aaneengesloten periode van ten hoogste 21 dagen in de maand december". In
die periode geldt de bezorgtermijn alleen voor losse brieven die op tijd en voldoende gefrankeerd op een dienstverleningspunt zijn
aangeboden. -/
@[artikel "3" 2]
def art3_lid2_magPeriode (l : Looptijd) : Bool :=
  match l.totEnMet with
  | none => false
  | some e => l.van.maand == 12 && e.maand == 12 && l.van.jaar == e.jaar && decide (l.van.nr ≤ e.nr) &&
      decide (e.nr - l.van.nr + 1 ≤ 21)

/-- Art. 3 lid 1 en 2: geldt de bezorgtermijn van art. 4a van het Postbesluit voor een losse brief die op datum `d` is aangeboden? -/
@[artikel "3" 1, artikel "3" 2]
def art3_termijnGeldt (periode : Option Looptijd) (d : Datum) (tijdigOpPunt voldoendeGefrankeerd : Bool) : Bool :=
  !periode.any (fun l => art3_lid2_magPeriode l && l.geldtOp d) || (tijdigOpPunt && voldoendeGefrankeerd)

/-- Drie weken mag, een dag langer niet, en doorlopen tot in januari ook niet. -/
theorem art3_lid2_grenzen :
    art3_lid2_magPeriode ⟨⟨2026, 12, 7⟩, some ⟨2026, 12, 27⟩⟩ = true ∧
    art3_lid2_magPeriode ⟨⟨2026, 12, 6⟩, some ⟨2026, 12, 27⟩⟩ = false ∧
    art3_lid2_magPeriode ⟨⟨2026, 12, 20⟩, some ⟨2027, 1, 2⟩⟩ = false := by decide

/-- **Buiten de aangewezen periode geldt de termijn altijd**, ook voor een brief uit de brievenbus. -/
theorem art3_buitenPeriode (l : Looptijd) (d : Datum) (p f : Bool) (hd : d.nr < l.van.nr ∨ ∀ e, l.totEnMet = some e → e.nr < d.nr) :
    art3_termijnGeldt (some l) d p f = true := by
  have : (art3_lid2_magPeriode l && l.geldtOp d) = false := by
    cases he : l.totEnMet with
    | none => simp [art3_lid2_magPeriode, he]
    | some e =>
      have : l.geldtOp d = false := by
        simp only [Looptijd.geldtOp, he, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases hd with h | h
        · exact Or.inl (Nat.not_le.2 h)
        · exact Or.inr (Nat.not_le.2 (h e he))
      simp [this]
  simp [art3_termijnGeldt, this]

end Wetgeving.Postregeling2009
