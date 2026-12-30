import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelenoverdracht
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers

/-!
# De Wet op de rechterlijke organisatie en Boek 2 Burgerlijk Wetboek: uitkoop bij de ondernemingskamer

De ondernemingskamer behandelt "zaken als bedoeld in Boek 2 van het Burgerlijk Wetboek" (art. 66 lid 1). Boek 2 zegt zelf welke dat zijn; hier staat de
uitkoop van een kleine aandeelhouder (art. 2:92a).
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

open BurgerlijkWetboek (Uitkooprechter art2_92a_rechter)

/-- Art. 66 lid 1: wijst Boek 2 voor de uitkoop de ondernemingskamer aan, dan is het een van haar zaken. -/
@[artikel "66" 1]
def Ondernemingszaak.vanUitkoop : Uitkooprechter → Option Ondernemingszaak
  | .ondernemingskamer => some .boek2BurgerlijkWetboek
  | .hogeRaad | .rechtbank => none

/-- De kamer die de uitkoop in deze ronde behandelt. -/
@[artikel "66" 1]
def uitkoopkamer (ronde : Nat) : Option Kamer := ((art2_92a_rechter ronde).bind Ondernemingszaak.vanUitkoop).map fun _ => .ondernemingskamer

/-- **Een uitkoop begint altijd in Amsterdam, en slaat de rechtbank over.** Waar de vennootschap ook zit, de eerste ronde is bij het gerechtshof
Amsterdam; daarna is er alleen nog cassatie en komt geen andere kamer eraan te pas. -/
theorem uitkoop_inAmsterdam (ronde : Nat) : (art2_92a_rechter 0).bind Ondernemingszaak.vanUitkoop = some .boek2BurgerlijkWetboek ∧
    (uitkoopkamer 0).bind (·.alleenHof) = some .amsterdam ∧
    (ronde ≠ 0 → uitkoopkamer ronde = none) ∧ ∀ n, art2_92a_rechter n ≠ some .rechtbank := by
  refine ⟨rfl, by decide, fun h => ?_, fun n => ?_⟩
  · match ronde, h with
    | 1, _ => rfl
    | _ + 2, _ => rfl
  · match n with
    | 0 | 1 => decide
    | _ + 2 => simp [art2_92a_rechter]

end Wetgeving.WetOpDeRechterlijkeOrganisatie
