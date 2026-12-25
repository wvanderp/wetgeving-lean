import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik

/-!
# Scenario: een glas wijn bij de kapper

Een kapper in Winkelcentrum Maaswijk schenkt op zaterdag gratis prosecco voor klanten. Mag dat? En als de zaak dicht is voor een besloten feestje? Wie is er in
overtreding, de kapper of de klant?

Artikelen: APV 2:48 en art. 25 en 45 Alcoholwet. De kapper is verzonnen.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.WijnBijDeKapper

open Samenloop

def prosecco : Alcoholwet.Drank := { promille := 110, wijn := true }
def klant : Drinker := { leeftijd := 50, plaats := publiekGebouw, gebied := some .winkelcentrumMaaswijk, drank := prosecco }

/-- **De uitkomst.** De kapper mag het niet toelaten zolang de zaak open is voor klanten, ook niet gratis. De volwassen klant overtreedt zelf niets.
Is de zaak dicht voor het publiek, dan mag het wel. -/
theorem uitkomst :
    Alcoholwet.art25_lid2_verboden { openVoorPubliek := true } prosecco = true ∧ klant.overtreedt = [] ∧
    Alcoholwet.art25_lid2_verboden { openVoorPubliek := false } prosecco = false := by
  decide +kernel

/-- Een klant van 17 is wel zelf strafbaar. -/
theorem jongeKlant : { klant with leeftijd := 17 }.overtreedt = [.alcoholwet45] := by decide +kernel

end Wetgeving.APVNissewaard2020.Scenarios.WijnBijDeKapper
