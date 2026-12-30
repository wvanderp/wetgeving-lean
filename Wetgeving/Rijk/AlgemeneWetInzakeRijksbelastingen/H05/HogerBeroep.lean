import Basis.Verwijzing

/-!
# Algemene wet inzake rijksbelastingen, hoofdstuk V: hoger beroep in belastingzaken

Bron: BWBR0002320, toestand 2026-10-01_0. Art. 27h. <https://wetten.overheid.nl/BWBR0002320/2026-10-01>
-/

namespace Wetgeving.AlgemeneWetInzakeRijksbelastingen

/-- Wie een belastingzaak kent (art. 27h lid 1). -/
@[artikel "27h" 1]
inductive Belastingpartij where
  /-- `bevoegdBijRechtbank`: hij kon beroep instellen bij de rechtbank (art. 26a). -/
  | belanghebbende (bevoegdBijRechtbank : Bool)
  | inspecteur
  | ander
  deriving DecidableEq, Repr

/-- Art. 27h lid 1: alleen de belanghebbende die in beroep kon, en de inspecteur, kunnen in hoger beroep. -/
@[artikel "27h" 1]
def Belastingpartij.kanHogerBeroep : Belastingpartij → Bool
  | .belanghebbende b => b
  | .inspecteur => true
  | .ander => false

/-- Art. 27h lid 2: welke bepalingen over het beroep bij de rechtbank ook in hoger beroep gelden. Art. 26c, over het begin van de
termijn, staat er niet bij. -/
@[artikel "27h" 2]
def art27h_lid2_geldt (art : String) (lid : Nat) : Bool :=
  [("24a", 3), ("26a", 3), ("26b", 1)].contains (art, lid) ||
    ["27c", "27d", "27e", "27f", "27g", "27ga", "27gb", "27gc", "27gd", "27ge"].contains art

/-- Hoe ver een zaak is na de uitspraak van de rechtbank. -/
inductive Procesfase where
  /-- De termijn voor hoger beroep loopt nog. -/
  | termijnLoopt
  /-- Die termijn is voorbij zonder hoger beroep. -/
  | geenHogerBeroep
  | hogerBeroepLoopt
  /-- Het hof heeft beslist, maar cassatie kan nog of loopt. -/
  | cassatieOpen
  | onherroepelijk
  deriving DecidableEq, Repr

/-- Art. 27h lid 3: de uitspraak van de rechtbank werkt niet zolang hoger beroep kan, en daarna tot op het hoger beroep
"onherroepelijk is beslist". Niet bij beroep tegen niet tijdig beslissen. -/
@[artikel "27h" 3]
def art27h_lid3_opgeschort (nietTijdigBeroep : Bool) (f : Procesfase) : Bool :=
  !nietTijdigBeroep && [.termijnLoopt, .hogerBeroepLoopt, .cassatieOpen].contains f

/-- **Een buitenstaander en wie niet in beroep kon, kunnen ook niet in hoger beroep; de inspecteur altijd wel.** -/
theorem art27h_lid1_wie (b : Bool) : (Belastingpartij.belanghebbende b).kanHogerBeroep = b ∧ Belastingpartij.inspecteur.kanHogerBeroep = true ∧
    Belastingpartij.ander.kanHogerBeroep = false := ⟨rfl, rfl, rfl⟩

/-- **Van drie artikelen gaat maar één lid mee.** Eén beroepschrift tegen meer uitspraken kan ook in hoger beroep, en een bezwaar tegen de boete geldt ook
de openbaarmaking. Wie in beroep kan, regelt lid 1 zelf en niet art. 26a lid 1. -/
theorem art27h_lid2_leden : [1, 2, 3].filter (art27h_lid2_geldt "24a") = [3] ∧ [1, 2, 3].filter (art27h_lid2_geldt "26a") = [3] ∧
    [1, 2].filter (art27h_lid2_geldt "26b") = [1] ∧ art27h_lid2_geldt "27ge" 1 = true ∧ art27h_lid2_geldt "27h" 1 = false := by decide

end Wetgeving.AlgemeneWetInzakeRijksbelastingen
