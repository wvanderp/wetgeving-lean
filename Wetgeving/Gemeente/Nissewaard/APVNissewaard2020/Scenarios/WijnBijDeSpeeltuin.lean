import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik

/-!
# Scenario: een glas wijn bij de speeltuin

Ouders zitten op een bankje bij een openbare speeltuin met een wipkip en een glijbaan, in een woonwijk die niet in een van de twintig gebieden op de kaart ligt. Een van
hen (38) schenkt een glas wijn in. Mag dat? En op het veldje ernaast, zonder toestellen? En op het speeltoestel in de eigen tuin?

Artikelen: APV 2:48 en gebied 21 van het aanwijzingsbesluit, dat voor elke openbare speelplaats met speeltoestellen in de hele gemeente geldt. De
ouders zijn verzonnen. Waar de speelplaats precies ophoudt, is een feit van de zaak.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.WijnBijDeSpeeltuin

open Samenloop

def wijn : Alcoholwet.Drank := { promille := 130, wijn := true }
def ouder : Drinker := { leeftijd := 38, plaats := park, gebied := some .speelplaatsMetToestellen, drank := wijn }

/-- **De uitkomst.** Bij de speeltoestellen mag het niet, ook al staat de speeltuin op geen kaart. Op het veldje ernaast mag het wel,
net als in de eigen tuin. -/
theorem uitkomst :
    ouder.overtreedt = [.apv2_48] ∧ { ouder with gebied := none }.overtreedt = [] ∧
    { ouder with plaats := tuin }.overtreedt = [] := by
  decide +kernel

end Wetgeving.APVNissewaard2020.Scenarios.WijnBijDeSpeeltuin
