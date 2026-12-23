import wetgeving.Basis.Kalender

/-!
# Basis: looptijd van een besluit en kloktijden

Lokale besluiten gelden van een datum tot en met een datum (of tot intrekking). `Looptijd`
legt dat vast, zodat een APV-norm kan vragen of een aanwijzing op een dag geldt.
-/

namespace Wetgeving

/-- De periode waarin een regeling of besluit geldt. -/
structure Looptijd where
  /-- Eerste dag waarop het besluit geldt. -/
  van : Datum
  /-- Laatste dag waarop het geldt; `none` als er geen einddatum is vastgesteld. -/
  totEnMet : Option Datum := none
  deriving DecidableEq, Repr

namespace Looptijd

/-- Geldt het besluit op datum `d`? -/
def geldtOp (l : Looptijd) (d : Datum) : Bool :=
  decide (l.van.nr ≤ d.nr) &&
    match l.totEnMet with
    | none => true
    | some e => decide (d.nr ≤ e.nr)

/-- Een besluit zonder einddatum blijft gelden. -/
theorem geldtOp_blijft (l : Looptijd) (h : l.totEnMet = none) (a b : Datum)
    (hab : a.nr ≤ b.nr) (ha : l.geldtOp a = true) : l.geldtOp b = true := by
  simp only [geldtOp, h, Bool.and_true, decide_eq_true_eq] at ha ⊢
  exact Nat.le_trans ha hab

end Looptijd

/-- De peildatum van dit project (APV Nissewaard, CVDR639813 versie 8). -/
def peildatum : Datum := ⟨2024, 2, 9⟩

/-- Kloktijd als minuten na middernacht. -/
def klok (uur minuut : Nat) : Nat := uur * 60 + minuut

/-- Ligt een minuut in het tijdvak `[van, tot)`? Een tijdvak dat over middernacht heen loopt,
splits je over twee kalenderdagen. -/
def inTijdvak (van tot minuut : Nat) : Bool := decide (van ≤ minuut) && decide (minuut < tot)

example : (Looptijd.mk ⟨2024, 1, 1⟩ (some ⟨2024, 12, 31⟩)).geldtOp peildatum = true := by decide

end Wetgeving
