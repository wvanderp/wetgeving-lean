import Basis.Verwijzing

/-!
# Wetboek van Strafvordering, Boek 4, titel II: de ondergrens van twaalf jaar (art. 486)

Los van de andere modules, zodat ook het Wetboek van Strafrecht (jeugdstrafrecht) hem kan gebruiken.

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 486: vervolgen kan alleen voor een feit begaan vanaf de twaalfde verjaardag; `leeftijd` in jaren bij het feit. -/
@[artikel "486"]
def art486_vervolgbaar (leeftijd : Nat) : Bool := decide (12 ≤ leeftijd)

/-- De grens geldt voor de leeftijd bij het feit, niet bij de vervolging: wie als elfjarige iets deed, kan ook later niet worden vervolgd. -/
theorem art486_elf : art486_vervolgbaar 11 = false ∧ art486_vervolgbaar 12 = true := by decide

end Wetgeving.WetboekVanStrafvordering
