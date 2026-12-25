import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik
import Wetgeving.Rijk.Wegenverkeerswet1994.H02.Alcohol
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.VeiligheidEnOrde

/-!
# Scenario: na het drinken naar huis

Jip (20, rijbewijs sinds een jaar) heeft thuis bij een vriend gedronken, wat mag. Om één uur 's nachts moet Jip naar huis. De blaastest zou 300 microgram
aangeven. Mag Jip lopen, fietsen of rijden? En bij 150 microgram?

Artikelen: art. 426 en 430b Wetboek van Strafrecht en art. 8 Wegenverkeerswet 1994. Jip is verzonnen.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.DronkenNaarHuis

open Samenloop
open WetboekVanStrafrecht Wegenverkeerswet1994
def rijbewijs : Art8_Rijbewijs := { leeftijdEerste := 19, jarenSindsEerste := 1 }
def fiets (adem : Nat) : Art8_Bestuurder := { rijbewijsNodig := false, rijbewijs := some rijbewijs, uitslag := { adem := some adem } }
def auto (adem : Nat) : Art8_Bestuurder := { rijbewijsNodig := true, rijbewijs := some rijbewijs, uitslag := { adem := some adem } }
/-- Jip loopt over straat, zonder drank in de hand. -/
def lopend (kennelijkDronken : Bool) : Drinker :=
  { leeftijd := 20, plaats := straat, drank := { promille := 50 }, gebruikt := false, open_ := false, kennelijkDronken }

/-- **De uitkomst.** Met 300 microgram mag Jip niet fietsen en niet rijden. Met 150 mag fietsen wel en autorijden niet, omdat Jip beginner is.
Lopen mag, behalve als Jip kennelijk dronken is. -/
theorem uitkomst :
    art8_verboden (fiets 300) = true ∧ art8_verboden (auto 300) = true ∧
    art8_verboden (fiets 150) = false ∧ art8_verboden (auto 150) = true ∧
    (lopend false).overtreedt = [] ∧ (lopend true).overtreedt = [.strafrecht430b] := by
  decide +kernel

/-- Verstoort Jip dronken ook de orde, dan geldt daarnaast art. 426. Bij herhaling binnen een jaar gaat het maximum van € 550 naar € 5.500. -/
theorem herrie :
    (art426_toepasselijk true true false false none).map (·.overtredingsmaxima.geldboete) = some 550 ∧
    (art426_toepasselijk true true false false (some 100)).map (·.overtredingsmaxima.geldboete) = some 5500 := by
  decide

end Wetgeving.APVNissewaard2020.Scenarios.DronkenNaarHuis
