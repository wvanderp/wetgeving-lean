import Basis.Verwijzing
import Basis.Kalender

/-!
# Burgerlijk Wetboek Boek 1, art. 1:233: minderjarigheid

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:233: jonger dan achttien jaar en niet met toepassing van art. 1:253ha meerderjarig verklaard. -/
@[artikel "1:233"]
def art1_233_minderjarig (geboren op : Datum) (meerderjarigVerklaard : Bool := false) : Bool :=
  !geboren.leeftijdBereikt op 18 && !meerderjarigVerklaard

example : art1_233_minderjarig ⟨2006, 2, 10⟩ ⟨2024, 2, 9⟩ = true ∧
    art1_233_minderjarig ⟨2006, 2, 9⟩ ⟨2024, 2, 9⟩ = false := by decide

end Wetgeving.BurgerlijkWetboek
