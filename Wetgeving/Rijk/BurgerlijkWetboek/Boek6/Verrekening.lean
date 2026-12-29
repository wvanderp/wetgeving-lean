import Basis.Verwijzing
import Basis.Tijd

/-!
# Burgerlijk Wetboek Boek 6: verrekening (art. 6:127 en 6:129)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een vordering die iemand tegenover zijn eigen schuld zet. -/
@[artikel "6:127" 2, artikel "6:127" 3]
structure Tegenvordering where
  /-- "jegens dezelfde wederpartij" -/
  zelfdeWederpartij : Bool
  /-- De prestatie "beantwoordt aan zijn schuld", bijvoorbeeld geld tegenover geld. -/
  beantwoordt : Bool
  /-- Hij mag zijn eigen schuld al betalen. -/
  magBetalen : Bool
  /-- Hij kan betaling van de vordering afdwingen. -/
  afdwingbaar : Bool
  /-- Lid 3: vordering en schuld vallen "in van elkaar gescheiden vermogens". -/
  gescheidenVermogens : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:127 lid 2 en 3: de bevoegdheid tot verrekening. -/
@[artikel "6:127" 2, artikel "6:127" 3]
def Tegenvordering.magVerrekenen (t : Tegenvordering) : Bool := t.zelfdeWederpartij && t.beantwoordt && t.magBetalen && t.afdwingbaar && !t.gescheidenVermogens

/-- Art. 6:127 lid 1: na de verklaring gaan beide "tot hun gemeenschappelijk beloop teniet". Uitkomst: wat van de schuld en van de vordering overblijft. -/
@[artikel "6:127" 1]
def art6_127_lid1_rest (t : Tegenvordering) (verklaard : Bool) (schuld vordering : Nat) : Nat × Nat :=
  if verklaard && t.magVerrekenen then (schuld - min schuld vordering, vordering - min schuld vordering) else (schuld, vordering)

/-- **Na verrekening is er hooguit nog één schuld over, en niemand wint of verliest erbij.** Zonder verklaring verandert er niets. -/
theorem art6_127_eenOver (t : Tegenvordering) (s v : Nat) (h : t.magVerrekenen = true) : let r := art6_127_lid1_rest t true s v
    (r.1 = 0 ∨ r.2 = 0) ∧ r.1 + v = r.2 + s ∧ art6_127_lid1_rest t false s v = (s, v) := by
  simp only [art6_127_lid1_rest, h, Bool.and_self, ite_true, Bool.false_and, Bool.false_eq_true, ite_false, and_true]
  omega

/-- Art. 6:129 lid 1 en 2: tot welke dag de verrekening terugwerkt: de dag waarop zij kon, maar niet verder dan het einde van de laatste termijn waarover al rente is
betaald. -/
@[artikel "6:129" 1, artikel "6:129" 2]
def art6_129_werktTerugTot (bevoegdSinds : Dag) (renteBetaaldTot : Option Dag) : Dag := renteBetaaldTot.elim bevoegdSinds (max bevoegdSinds)

/-- **Betaalde rente komt niet terug door te verrekenen.** -/
theorem art6_129_betaaldeRente (b r : Dag) : r ≤ art6_129_werktTerugTot b (some r) ∧ b ≤ art6_129_werktTerugTot b (some r) ∧ art6_129_werktTerugTot b none = b :=
  ⟨Nat.le_max_right b r, Nat.le_max_left b r, rfl⟩

end Wetgeving.BurgerlijkWetboek
