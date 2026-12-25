import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Drank

/-!
# Scenario: drinken thuis en in de tuin, midden in het drankverbod

Noor (45) woont in het centrum van Spijkenisse, midden in een gebied met een drankverbod. In huis en in de afgesloten achtertuin wordt
bier en wijn gedronken. Een neef van 16 drinkt een biertje mee en een gast is flink dronken. Mag dat? En wat verandert er als het feest
naar de stoep verhuist, of als iemand de neef dronken voert?

Artikelen: APV 2:48, art. 45 en 45a Alcoholwet, art. 151f en 430b Wetboek van Strafrecht. Iedereen is verzonnen. Aangenomen is dat de tuin
een besloten plaats is. Bij een open voortuin zonder hek is dat minder zeker.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.FeestjeInDeTuin

open Samenloop

def bier : Alcoholwet.Drank := { promille := 50 }

/-- Een gast op het feest. -/
def gast (leeftijd : Nat) (plaats : H1.Plaats) (dronken : Bool) : Drinker :=
  { leeftijd, plaats, gebied := some .spijkenisseCentrum, drank := bier, kennelijkDronken := dronken }

/-- **De uitkomst.** Binnen en in de tuin mag het, op elke leeftijd en ook als iemand dronken is. Noor mag de neef daar een biertje geven. -/
theorem uitkomst (leeftijd : Nat) (dronken : Bool) :
    (gast leeftijd woning dronken).overtreedt = [] ∧ (gast leeftijd tuin dronken).overtreedt = [] ∧
    Alcoholwet.art45a_lid1_verboden 45 leeftijd tuin.openVoorPubliek false bier = false :=
  ⟨prive_mag _ rfl (by show ¬ H1.art1_1_weg woning; decide), prive_mag _ rfl (by show ¬ H1.art1_1_weg tuin; decide),
    (Alcoholwet.art45_thuis leeftijd 45 false false bier none).2⟩

/-- Op de stoep is alles anders: Noor mag er niet drinken, de neef mag geen drank bij zich hebben, Noor mag de neef niets geven, en de
dronken gast overtreedt twee regels. -/
theorem opDeStoep :
    (gast 45 straat false).overtreedt = [.apv2_48] ∧ (gast 16 straat false).overtreedt = [.alcoholwet45] ∧
    Alcoholwet.art45a_lid1_verboden 45 16 straat.openVoorPubliek false bier = true ∧
    (gast 45 straat true).overtreedt = [.apv2_48, .strafrecht430b] := by
  decide +kernel

/-- De grens thuis: iemand onder de achttien dronken maken is een misdrijf, ook in de eigen woonkamer. -/
theorem neefDronkenVoeren :
    WetboekVanStrafrecht.art151f_toepasselijk (.dronkenMaken 16) .geen = some WetboekVanStrafrecht.art151f_lid1 := by
  decide

end Wetgeving.APVNissewaard2020.Scenarios.FeestjeInDeTuin
