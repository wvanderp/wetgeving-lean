import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik

/-!
# Scenario: een buurtfeest op straat in Akkers-centrum

Een bewonersgroep houdt op zaterdag 19 juni 2027 een buurtfeest op een plein in Akkers-centrum, een gebied met een drankverbod. Zij willen bier en wijn
verkopen. Wat is daarvoor nodig? Mogen bezoekers er dan drinken, en ook hun eigen meegebrachte bier? En de dag erna?

Artikelen: APV 2:48 lid 2 onder b, art. 3, 35 en 45 Alcoholwet. Het feest is verzonnen. Voor het feest zelf kan ook een melding of vergunning voor een
evenement nodig zijn (APV 2:25); dat valt buiten dit scenario.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.BuurtfeestInDeAkkers

open Samenloop
open Alcoholwet
def bier : Drank := { promille := 50 }
def jenever : Drank := { promille := 350 }
def feestdag : Dag := (⟨2027, 6, 19⟩ : Datum).nr

/-- De ontheffing van de burgemeester voor één dag, met een leider van 40 jaar. -/
def ontheffing : Art35_Ontheffing := ⟨feestdag, feestdag, true, ⟨40, false⟩⟩

def bezoeker : Drinker :=
  { leeftijd := 30, plaats := straat, gebied := some .akkersCentrum, dag := feestdag, drank := bier }

/-- **De uitkomst.** Zonder ontheffing mogen de bewoners geen bier verkopen en mogen bezoekers er niet drinken. Met een ontheffing mag allebei.
APV 2:48 zet het verbod voor de hele plaats opzij, dus ook voor eigen bier. De dag erna geldt het verbod weer. -/
theorem uitkomst :
    art35_lid1_kanWorden ontheffing = true ∧
    art3_lid1_overtreding .elders [⟨bier, false, false, true, true⟩] false none feestdag = true ∧
    art3_lid1_overtreding .elders [⟨bier, false, false, true, true⟩] false (some ontheffing) feestdag = false ∧
    bezoeker.overtreedt = [.apv2_48] ∧ { bezoeker with ontheffing35 := some ontheffing }.overtreedt = [] ∧
    { bezoeker with ontheffing35 := some ontheffing, dag := feestdag + 1 }.overtreedt = [.apv2_48] := by
  decide +kernel

/-- Jenever verkopen mag ook met de ontheffing niet, en een bezoeker van 17 mag er niets drinken. -/
theorem grenzen :
    art3_lid1_overtreding .elders [⟨jenever, false, false, true, true⟩] false (some ontheffing) feestdag = true ∧
    { bezoeker with ontheffing35 := some ontheffing, leeftijd := 17 }.overtreedt = [.alcoholwet45] := by
  decide +kernel

/-- Gratis uitdelen door buren is geen horecabedrijf. Dan is geen ontheffing nodig om te schenken, maar drinken mag er nog steeds niet. -/
theorem gratisBier :
    art3_lid1_overtreding .elders [⟨bier, false, true, true, true⟩] false none feestdag = false ∧
    bezoeker.overtreedt = [.apv2_48] := by decide +kernel

end Wetgeving.APVNissewaard2020.Scenarios.BuurtfeestInDeAkkers
