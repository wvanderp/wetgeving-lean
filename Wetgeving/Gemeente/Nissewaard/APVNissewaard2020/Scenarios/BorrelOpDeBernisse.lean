import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik
import Wetgeving.Rijk.Scheepvaartverkeerswet.H07.Alcohol

/-!
# Scenario: een borrel op en langs de Bernisse

Vrienden (allemaal boven de achttien) picknicken met bier langs de Bernisse, buiten de aangewezen gebieden. Daarna varen zij een stuk, de een in een kano en de
ander in een motorsloep van zes meter. Mag het bier op de oever? En aan boord?

Artikelen: APV 2:48 en art. 27 Scheepvaartverkeerswet. De vrienden zijn verzonnen. Aangenomen is dat de Bernisse daar openstaat voor scheepvaart en dat de provincie
beheerder is; voor de uitkomst telt alleen het eerste. De Algemene verordening Recreatieschap Voorne-Putten 2021 is gelezen en noemt alcohol niet.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.BorrelOpDeBernisse

open Samenloop
open Scheepvaartverkeerswet
def bernisse : Water := { openVoorScheepvaart := true, beheerder := .provincie }
def opDeOever : Drinker := { leeftijd := 24, plaats := park, drank := { promille := 50 } }
def kano (adem : Nat) : Art27_Vaart := { water := bernisse, lengteCm := 450, voortbeweging := .spierkracht, adem := some adem }
def sloep (adem : Nat) : Art27_Vaart := { water := bernisse, lengteCm := 600, voortbeweging := .motor 10, adem := some adem }

/-- **De uitkomst.** Op de oever mag het. Drinken aan boord is op zich niet verboden. Wie de sloep vaart, mag niet boven 220 microgram komen. In de
kano geldt die grens pas als je anderen hindert. Aangemeerd geldt zij niet. -/
theorem uitkomst :
    opDeOever.overtreedt = [] ∧ art27_verboden (sloep 200) = false ∧ art27_verboden (sloep 300) = true ∧
    art27_verboden (kano 300) = false ∧ art27_verboden { kano 300 with belemmertVerkeer := true } = true ∧
    art27_verboden { sloep 300 with varend := false } = false := by
  decide +kernel

/-- Voor de kano is de wet niet duidelijk: letterlijk gelezen geldt de grens ook zonder hinder. -/
theorem kanoLetterlijk : art27_verboden (kano 300) .letterlijk = true := by decide

end Wetgeving.APVNissewaard2020.Scenarios.BorrelOpDeBernisse
