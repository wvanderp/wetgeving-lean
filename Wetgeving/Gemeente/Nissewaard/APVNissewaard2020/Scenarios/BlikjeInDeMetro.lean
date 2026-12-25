import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik
import Wetgeving.Rijk.WetPersonenvervoer2000.H04.Reizigers

/-!
# Scenario: een blikje bier bij metro Heemraadlaan

Mo (22) wacht op 25 december 2026 op metrostation Heemraadlaan en trekt een blikje bier open. Daarna stapt Mo in en drinkt verder. Mag dat? En op een metrostation
buiten een aangewezen gebied?

Artikelen: APV 2:48 (gebied 6), art. 72, 73 en 101 Wet personenvervoer 2000 en art. 52 en 53 Besluit personenvervoer 2000. Mo is verzonnen. De
reisregels van de RET (ret.nl/reisregels, gelezen op 25 december 2026) verbieden "alcohol of drugs te gebruiken in onze voertuigen, stations en op
haltes". Aangenomen is dat de RET dit ter plaatse duidelijk aangeeft.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.BlikjeInDeMetro

open Samenloop
open WetPersonenvervoer2000
def bier : Alcoholwet.Drank := { promille := 50 }
/-- De reisregel "Geen alcohol of drugs" van de RET. -/
def reisregel : Aanwijzing := { kenbaar := true }
/-- Mo buiten bij het station. -/
def mo : Drinker := { leeftijd := 22, plaats := straat, gebied := some .metrostationHeemraadlaan, drank := bier }

/-- **De uitkomst.** Buiten bij station Heemraadlaan verbiedt de APV het. In het station en in de metro verbieden de reisregels het, met de Wet
personenvervoer erachter. Die regel geldt op elk station en in elke bus van de RET, dus ook buiten het gebied. -/
theorem uitkomst :
    mo.overtreedt = [.apv2_48] ∧ { mo with plaats := publiekGebouw }.overtreedt = [] ∧
    art73_verboden reisregel false = true ∧ art101_lid1_straf.maximumGeldboete .overtreding = 5500 := by
  decide +kernel

/-- Het gaat om gebruiken. Met een dicht blikje reizen mag. Wie kennelijk dronken is, mag er ook zonder blikje niet zijn. -/
theorem dichtOfDronken :
    { mo with gebruikt := false, open_ := false }.overtreedt = [] ∧ art73_verboden reisregel true = false ∧
    art72_verboden .voertuig .d_kennelijkDronken = true := by
  decide +kernel

end Wetgeving.APVNissewaard2020.Scenarios.BlikjeInDeMetro
