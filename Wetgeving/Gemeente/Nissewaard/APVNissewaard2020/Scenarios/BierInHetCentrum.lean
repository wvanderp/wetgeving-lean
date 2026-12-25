import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Drankgebruik
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Strafbepaling

/-!
# Scenario: een blikje bier op straat in Spijkenisse Centrum

Sam (25) koopt op eerste kerstdag 2026 een blikje bier en loopt door het centrum van Spijkenisse. Mag Sam het blikje daar opendrinken? Mag
Sam het open bij zich houden, of dicht? En als Sam eerst het gebied uit loopt? Wat kan het kosten?

Artikelen: APV 2:48 en 6:1, het aanwijzingsbesluit van 2022 (gebied 12) en art. 1 Alcoholwet. Sam is verzonnen. Het centrum ligt tussen
Schenkelweg, Ruwaard van Puttenweg, Hekelingseweg en Groene Kruisweg.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.BierInHetCentrum

open Samenloop

def bier : Alcoholwet.Drank := { promille := 50 }

/-- Sam op straat in het centrum. -/
def sam : Drinker := { leeftijd := 25, plaats := straat, gebied := some .spijkenisseCentrum, drank := bier }

/-- **De uitkomst.** In het centrum:

1. drinken mag niet;
2. een open blikje vasthouden zonder te drinken mag ook niet;
3. een dicht blikje mag wel;
4. alcoholvrij bier (0,0% tot en met 0,5%) mag wel;
5. één straat buiten het gebied mag het bier gewoon open. -/
theorem uitkomst :
    sam.overtreedt = [.apv2_48] ∧
    { sam with gebruikt := false }.overtreedt = [.apv2_48] ∧
    { sam with gebruikt := false, open_ := false }.overtreedt = [] ∧
    { sam with drank := { promille := 5 } }.overtreedt = [] ∧
    { sam with gebied := none }.overtreedt = [] := by
  decide +kernel

/-- De straf. De APV noemt 2:48 per ongeluk twee keer: met ten hoogste drie maanden hechtenis of € 5.500, en met ten hoogste € 550.
Dat zijn maxima; het gewone boetebedrag stelt het Openbaar Ministerie vast. -/
theorem straf :
    H6.art6_1_regime (.art2_48 sam.apv2_48) = .dubbeleMaxima H6.art6_1_lid1_maximum H6.art6_1_lid2_maximum ∧
    H6.art6_1_lid1_maximum.alsSr.maximumGeldboete .overtreding = 5500 ∧
    H6.art6_1_lid2_maximum.alsSr.maximumGeldboete .overtreding = 550 := by
  decide +kernel

end Wetgeving.APVNissewaard2020.Scenarios.BierInHetCentrum
