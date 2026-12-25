import Wetgeving.Rijk.Postwet2009.H06.Postzegels
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Valsheid

/-!
# Het Wetboek van Strafrecht en de Postwet 2009: postzegels vervalsen en hergebruiken

Art. 216 lid 2 geldt voor zegels "die worden uitgegeven door een verlener van de universele postdienst als bedoeld in de Postwet 2009 met
daarop de vermelding «Nederland»". Wie zo'n verlener is, bepaalt art. 2 van de Postwet.
-/

namespace Wetgeving.WetboekVanStrafrecht

open Postwet2009 (Postvervoerbedrijf art2_lid1_g_verlener art36_lid1_verboden)

/-- Art. 216 lid 2: is deze postzegel zo beschermd als een zegel van het Rijk? -/
@[artikel "216" 2]
def art216_lid2_postzegel (uitgever : Postvervoerbedrijf) (vermeldtNederland : Bool) : Option ZegelOfMerk :=
  if art2_lid1_g_verlener uitgever && vermeldtNederland then some .postOfAfvalzegel else none

/-- **Een postzegel is beschermd of verboden, nooit allebei.** Staat er "Nederland" op, dan beschermt het strafrecht de zegel van de verlener,
en verbiedt art. 36 van de Postwet de zegel van ieder ander postbedrijf. -/
theorem art216_postwet36 (b : Postvervoerbedrijf) :
    (art216_lid2_postzegel b true).isSome = !art36_lid1_verboden b true ∧ art216_lid2_postzegel b false = none := by
  cases h : art2_lid1_g_verlener b <;> simp [art216_lid2_postzegel, art36_lid1_verboden, h]

/-- **Een postzegel namaken kost ten hoogste zes jaar, een gebruikte zegel schoonmaken drie.** De nagemaakte zegel plakken is even zwaar als
hem maken (art. 220), en de schoongemaakte plakken even zwaar als hem schoonmaken (art. 222 lid 2). -/
theorem postzegel_straffen (b : Postvervoerbedrijf) (h : art2_lid1_g_verlener b = true) :
    (art216_lid2_postzegel b true).bind (zegel_toepasselijk · .valsOfVervalst true) = some art216 ∧
    ((art216_lid2_postzegel b true).bind (art220_toepasselijk · true true true)).map (·.straf) = some art216.straf ∧
    art221_222_toepasselijk true true false = some art222_lid1 ∧ art221_222_toepasselijk true false true = some art222_lid2 ∧
    art222_lid2.straf = art222_lid1.straf ∧ art216.gevangenis = jaar 6 ∧ art222_lid1.gevangenis = jaar 3 := by
  simp only [art216_lid2_postzegel, h, Bool.and_self, ite_true, Option.bind_some]
  decide

end Wetgeving.WetboekVanStrafrecht
