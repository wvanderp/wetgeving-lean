import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Verval

/-!
# Burgerlijk Wetboek Boek 3, art. 3:310 lid 4: schade door een strafbaar feit

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>

De vordering tegen de dader verjaart niet zolang hij nog kan worden vervolgd. Wanneer dat is, volgt uit art. 70–77d van het [Wetboek van Strafrecht](../../WetboekVanStrafrecht/README.md).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 3:310 lid 4: de laatste dag van de vordering tegen de dader, met de strafrechtelijke verjaring. -/
@[artikel "3:310" 4]
def schadeDoorStrafbaarFeit (v : Vordering) (begin_ : WetboekVanStrafrecht.Verjaringsbegin) (f : WetboekVanStrafrecht.Verjaringsfeit) (vervolgingsdaden : List Dag := []) (daderOverleden : Bool := false) : Option Dag :=
  art3_310_lid4_laatsteDag v.laatsteDag (begin_.uiterlijk f vervolgingsdaden) daderOverleden

/-- **Bij een feit dat nooit verjaart, verjaart ook de schadevordering niet, tot de dader sterft.** Dan valt het slachtoffer terug op de gewone termijn, die allang voorbij kan zijn. -/
theorem art3_310_lid4_dood (v : Vordering) (b : WetboekVanStrafrecht.Verjaringsbegin) (f : WetboekVanStrafrecht.Verjaringsfeit) (h : f.termijn = none) :
    schadeDoorStrafbaarFeit v b f = none ∧ schadeDoorStrafbaarFeit v b f [] true = v.laatsteDag := by
  constructor
  · simp only [schadeDoorStrafbaarFeit, WetboekVanStrafrecht.Verjaringsbegin.uiterlijk, h, Option.map_none, art3_310_lid4_laatsteDag]
    cases v.laatsteDag <;> rfl
  · rfl

end Wetgeving.BurgerlijkWetboek
