import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.BeschikkingVanRechtswege
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Stichting

/-! # Ontheffing voor de jaarrekening van een stichting of bv (art. 2:300 lid 5 en 2:210 lid 8 van het Burgerlijk Wetboek, en art. 4:20b Awb) -/

namespace Wetgeving.BurgerlijkWetboek

/-- **Antwoordt de minister niet op tijd, dan hoeft een stichting geen jaarrekening te maken, een bv wel.** Art. 2:300 lid 5 maakt afdeling 4.1.3.3 Awb van toepassing, art. 2:210 lid 8 niet. Weigert hij op tijd, dan is er bij geen van beide een ontheffing. -/
theorem art2_300_lid5_ontheffingVanRechtswege (d : Dag) : Awb.art4_20b_beschikking true d (d + 1) none = some ⟨d⟩ ∧ Awb.art4_20b_beschikking true d (d + 1) (some d) = none ∧ Awb.art4_20b_beschikking false d (d + 1) none = none ∧
    art2_49_ontheffingMogelijk true false = false ∧ art2_101_lid7_ontheffing true false true .geen = false := by
  simp [Awb.art4_20b_beschikking, art2_49_ontheffingMogelijk, art2_101_lid7_ontheffing]

end Wetgeving.BurgerlijkWetboek
