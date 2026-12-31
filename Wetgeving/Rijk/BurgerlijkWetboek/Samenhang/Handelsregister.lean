import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsbewind
import Wetgeving.Rijk.Handelsregisterwet2007.H02.Inschrijving

/-!
# Samenhang: een onderneming onder bewind (art. 1:436 lid 3 van het Burgerlijk Wetboek) en art. 5 van de Handelsregisterwet 2007

De bewindvoerder laat zijn benoeming in het handelsregister zetten als een onderneming onder bewind staat. Of die onderneming daar staat, regelt de Handelsregisterwet.
-/

namespace Wetgeving.BurgerlijkWetboek

open Handelsregisterwet2007 (art5_inschrijfplicht)

/-- **Wie zaken doet met een winkelier onder bewind, kan dat in het handelsregister zien.** Is de eenmanszaak in Nederland gevestigd, dan moet zij er staan, en de bewindvoerder ook. Een
zaak in het buitenland hoeft er niet in te staan, maar art. 1:436 lid 3 maakt die uitzondering niet: ook dan moet de bewindvoerder zijn benoeming laten inschrijven. Zonder onderneming hoeft dat niet. -/
theorem art1_436_winkelier (registergoed : Bool) : art5_inschrijfplicht .natuurlijkPersoon true true false = true ∧
    (art1_436_verplicht registergoed true).contains .handelsregister = true ∧ art5_inschrijfplicht .natuurlijkPersoon false false false = false ∧
    (art1_436_verplicht registergoed true).contains .handelsregister = true ∧ (art1_436_verplicht registergoed false).contains .handelsregister = false := by cases registergoed <;> decide

end Wetgeving.BurgerlijkWetboek
