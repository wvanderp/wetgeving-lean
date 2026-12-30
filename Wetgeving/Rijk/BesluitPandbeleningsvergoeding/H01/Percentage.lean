import Basis.Kalender
import Basis.Verwijzing

/-!
# Besluit percentage pandbeleningsvergoeding: art. 1 en 2

Bron: BWBR0034949, toestand 1 juli 2014. <https://wetten.overheid.nl/BWBR0034949/2014-07-01>
-/

namespace Wetgeving.BesluitPandbeleningsvergoeding

/-- Art. 1 en 2: het hoogste percentage per maand, in honderdsten van een procent: 4,5; voor overeenkomsten van vóór 1 juli 2015 nog 9. -/
@[artikel "1", artikel "2"]
def art1_maandpercentage (gesloten : Dag) : Nat := if gesloten < Datum.nr ⟨2015, 7, 1⟩ then 900 else 450

/-- Op 1 juli 2015 is het maximum gehalveerd. -/
theorem art2_halvering : art1_maandpercentage (Datum.nr ⟨2015, 6, 30⟩) = 2 * art1_maandpercentage (Datum.nr ⟨2015, 7, 1⟩) ∧ art1_maandpercentage (Datum.nr ⟨2026, 12, 30⟩) = 450 := by decide +kernel

end Wetgeving.BesluitPandbeleningsvergoeding
