import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.BeschikkingVanRechtswege
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsbestuur

/-! # Ontheffing voor een verenigingsjaarrekening (art. 2:49 lid 6 en Awb 4:20b) -/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:49 lid 6 maakt op een verzoek om ontheffing de Awb-regeling voor
verleningen van rechtswege toepasselijk. Een tijdige afwijzing verhindert die
beschikking. De toets voor uitdrukkelijke verlening blijft gewichtige redenen
vereisen. -/
theorem art2_49_lid6_ontheffingVanRechtswege (d : Dag) :
    Awb.art4_20b_beschikking true d (d + 1) none = some ⟨d⟩ ∧
    Awb.art4_20b_beschikking true d (d + 1) (some d) = none ∧
    art2_49_ontheffingMogelijk true false = false := by
  simp [Awb.art4_20b_beschikking, art2_49_ontheffingMogelijk]

end Wetgeving.BurgerlijkWetboek
