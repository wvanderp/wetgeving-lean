import Wetgeving.Europa.AVG.H01.Toepassing
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H02.Registratie

/-!
# Wet kwaliteit incassodienstverlening en AVG: wie verantwoordelijk is voor het register

Art. 3 lid 3 wijst de minister aan als verwerkingsverantwoordelijke. Dat kan, omdat de wet zelf het doel van het register bepaalt (art. 4 onder 7 AVG).
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

/-- **De minister is verantwoordelijk voor alle gegevens in het register, ook die hij niet openbaar maakt**, zoals een boete. Dat hij het doel niet zelf koos, maakt niet uit: de wet wees hem aan. -/
theorem register_verantwoordelijke : (∃ g : Registergegeven, art3_lid5_openbaar g = false) ∧ AVG.art4_bijWetAangewezen true true = true ∧
    AVG.art4_verantwoordelijk false false = false := ⟨⟨.bestuurlijkeSanctie, rfl⟩, rfl, rfl⟩

end Wetgeving.WetKwaliteitIncassodienstverlening
