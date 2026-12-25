import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik

/-!
# Scenario: zeventien jaar met bier in een park zonder drankverbod

Robin (17) zit met Alex (18) op een grasveld in Nissewaard dat in geen enkel aangewezen gebied ligt. Alex heeft een krat bier gekocht en geeft Robin
een flesje. Wie overtreedt er wat? Maakt het uit of het flesje dicht is? En hoe zit het in de winkel?

Artikelen: APV 2:48, art. 20, 45 en 45a Alcoholwet. De personen zijn verzonnen.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.ZeventienInHetPark

open Samenloop

def bier : Alcoholwet.Drank := { promille := 50 }
def robin : Drinker := { leeftijd := 17, plaats := park, drank := bier }
def alex : Drinker := { leeftijd := 18, plaats := park, drank := bier }

/-- **De uitkomst.** Robin is strafbaar, ook met een dicht flesje. Alex mag zelf drinken, maar Robin niets geven. -/
theorem uitkomst :
    robin.overtreedt = [.alcoholwet45] ∧ { robin with gebruikt := false, open_ := false }.overtreedt = [.alcoholwet45] ∧
    alex.overtreedt = [] ∧ Alcoholwet.art45a_lid1_verboden 18 17 park.openVoorPubliek false bier = true := by
  decide +kernel

/-- De kassa. Alex laat een identiteitsbewijs zien en krijgt het krat. Is duidelijk dat het bier voor Robin is, dan mag de winkel het
ook aan Alex niet verkopen. -/
theorem inDeWinkel :
    let krat : Alcoholwet.Verstrekking := ⟨bier, true, false, false, true⟩
    Alcoholwet.art20_lid1_verboden { leeftijd := 18, gecontroleerd := true } krat = false ∧
    Alcoholwet.art20_lid1_verboden { leeftijd := 18, gecontroleerd := true, kennelijkVoorAnder := true } krat = true ∧
    Alcoholwet.art20_lid1_verboden { leeftijd := 17, gecontroleerd := true } krat = true := by
  decide

/-- Zodra Robin achttien is, mag hetzelfde flesje op hetzelfde grasveld wel. -/
theorem naDeVerjaardag : { robin with leeftijd := 18 }.overtreedt = [] := by decide +kernel

end Wetgeving.APVNissewaard2020.Scenarios.ZeventienInHetPark
