import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.TestamentairBewind
import Wetgeving.Rijk.Handelsregisterwet2007.H02.Inschrijving

/-!
# Samenhang: een geërfde onderneming onder bewind (art. 4:160 lid 2 van het Burgerlijk Wetboek) en art. 5 van de Handelsregisterwet 2007

Een testamentair bewind over een onderneming moet in het handelsregister. Of de onderneming daar zelf staat, regelt de Handelsregisterwet.
-/

namespace Wetgeving.BurgerlijkWetboek

open Handelsregisterwet2007 (art5_inschrijfplicht)

/-- **Wie zaken doet met de erfgenaam van een winkel onder bewind, kan dat bewind in het handelsregister vinden, ook als de winkel zelf er niet in hoeft.** Een eenmanszaak in het buitenland hoeft er niet in te staan, maar art. 4:160 lid 2
onder c maakt voor het bewind geen uitzondering, net als art. 1:436 lid 3 bij beschermingsbewind. Zonder onderneming hoeft geen van beide erin. -/
theorem art4_160_winkel (registergoederen aandelen : Bool) : art5_inschrijfplicht .natuurlijkPersoon true true false = true ∧ art5_inschrijfplicht .natuurlijkPersoon false false false = false ∧
    (art4_160_inschrijven registergoederen aandelen true).contains .handelsregister = true ∧ (art1_436_verplicht registergoederen true).contains .handelsregister = true ∧
    (art4_160_inschrijven registergoederen aandelen false).contains .handelsregister = false ∧ (art1_436_verplicht registergoederen false).contains .handelsregister = false := by cases registergoederen <;> cases aandelen <;> decide

end Wetgeving.BurgerlijkWetboek
