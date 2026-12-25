import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik

/-!
# Scenario: met een glas bier het terras af

Kim (30) drinkt een biertje op het terras van een café in het centrum van Spijkenisse. De vrienden van Kim staan op de stoep ernaast. Mag Kim met
het glas naar hen toe? En mag het café een flesje meegeven?

Artikelen: APV 2:48 lid 2 onder a, art. 1, 13, 20 en 45 Alcoholwet. Kim en het café zijn verzonnen; het café heeft een vergunning.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.VanTerrasNaarStraat

open Samenloop

def bier : Alcoholwet.Drank := { promille := 50 }
def cafe : Alcoholwet.Ruimte :=
  { besloten := true, bestemdVoorAlcoholTerPlaatse := true, verstrekkingen := [⟨bier, true, false, true, true⟩] }
def terras : Alcoholwet.Ruimte := { besloten := false, terras := true, bestemdVoorAlcoholTerPlaatse := true }

def kim : Drinker :=
  { leeftijd := 30, plaats := straat, gebied := some .spijkenisseCentrum, drank := bier, terras := some (terras, cafe) }

/-- **De uitkomst.** Op het terras mag het. Een stap ernaast niet meer. -/
theorem uitkomst : kim.overtreedt = [] ∧ { kim with terras := none }.overtreedt = [.apv2_48] := by decide +kernel

/-- Het café mag niets meegeven om elders op te drinken, van het terras niet en van binnen niet. -/
theorem flesjeMee :
    Alcoholwet.art13_lid1_verboden terras ⟨bier, true, false, false, true⟩ = true ∧
    Alcoholwet.art13_lid1_verboden cafe ⟨bier, true, false, false, true⟩ = true := by decide

/-- Het terras helpt een minderjarige niet, en wie kennelijk dronken is, mag het café er niet toelaten. -/
theorem nietVoorIedereen :
    { kim with leeftijd := 17 }.overtreedt = [.alcoholwet45] ∧ Alcoholwet.art20_lid4_verboden terras false true = true := by
  decide +kernel

/-- Bij een lunchroom die geen alcohol schenkt, geldt de uitzondering voor het terras niet: zelf meegebracht bier mag er niet. -/
theorem terrasZonderAlcohol :
    let lunchroom := { cafe with bestemdVoorAlcoholTerPlaatse := false, verstrekkingen := [⟨{ promille := 0 }, true, false, true, true⟩] }
    { kim with terras := some (terras, lunchroom) }.overtreedt = [.apv2_48] := by decide +kernel

end Wetgeving.APVNissewaard2020.Scenarios.VanTerrasNaarStraat
