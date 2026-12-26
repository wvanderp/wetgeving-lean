import Basis.Verwijzing

/-!
# Wet op de kansspelen, titel II (art. 8, 9 en 14): de staatsloterij

Bron: BWBR0002469, toestand 12 februari 2025 (`BWBR0002469_2025-02-12_0.xml`).
<https://wetten.overheid.nl/BWBR0002469/2025-02-12>

Wie de vergunning heeft en onder welke voorschriften, staat in de Beschikking Staatsloterij. Bedragen zijn in eurocent.
-/

namespace Wetgeving.WetOpDeKansspelen

/-- Een loterij met haar inleg en de uitgeloofde prijzen. -/
structure Loterij where
  /-- Een trekking wijst de nummers van de deelnamebewijzen aan waarop de prijzen vallen. -/
  trekkingOpNummer : Bool
  /-- Wat de deelnemers samen hebben betaald. -/
  inleg : Nat
  /-- Wat aan prijzen wordt uitgeloofd. -/
  prijzen : Nat
  deriving DecidableEq, Repr

/-- Art. 8 lid 2: een staatsloterij trekt nummers en looft "ten minste 60%" van de inleg uit aan prijzen. -/
@[artikel "8" 2]
def art8_lid2_staatsloterij (l : Loterij) : Bool := l.trekkingOpNummer && decide (60 * l.inleg ≤ 100 * l.prijzen)

/-- Art. 9 lid 1: de Kansspelautoriteit kan de vergunning "aan één rechtspersoon met volledige rechtsbevoegdheid" geven. -/
@[artikel "9" 1]
def art9_lid1_kanVerlenen (volledigRechtsbevoegd andereHouder : Bool) : Bool := volledigRechtsbevoegd && !andereHouder

/-- Art. 9 lid 2: de opbrengst na aftrek van prijzen en kosten gaat naar de Staat. -/
@[artikel "9" 2]
def art9_lid2_afdracht (l : Loterij) (kosten : Nat) : Nat := l.inleg - l.prijzen - kosten

/-- Art. 14: zonder machtiging van de vergunninghouder mag niemand "bij wijze van beroep of gewoonte" loten verkopen. -/
@[artikel "14"]
def art14_verkoopVerboden (gemachtigd beroepOfGewoonte : Bool) : Bool := !gemachtigd && beroepOfGewoonte

/-- **De Staat krijgt nooit meer dan 40% van de inleg.** Dat volgt uit de ondergrens voor de prijzen. -/
theorem art9_afdracht_hooguit40procent (l : Loterij) (kosten : Nat) (h : art8_lid2_staatsloterij l = true) :
    100 * art9_lid2_afdracht l kosten ≤ 40 * l.inleg := by
  simp only [art8_lid2_staatsloterij, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [art9_lid2_afdracht]
  omega

/-- Er is hooguit één staatsloterij: zolang iemand de vergunning heeft, kan een ander haar niet krijgen. -/
theorem art9_eenHouder (r : Bool) : art9_lid1_kanVerlenen r true = false := by simp [art9_lid1_kanVerlenen]

/-- Eén lot doorverkopen aan een vriend mag; er een gewoonte van maken niet. -/
theorem art14_eenLotDoorverkopen :
    art14_verkoopVerboden false false = false ∧ art14_verkoopVerboden false true = true ∧ art14_verkoopVerboden true true = false := by
  decide

end Wetgeving.WetOpDeKansspelen
