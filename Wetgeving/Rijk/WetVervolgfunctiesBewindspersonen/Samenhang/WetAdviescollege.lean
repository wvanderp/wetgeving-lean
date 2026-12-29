import Wetgeving.Rijk.WetAdviescollegeRechtspositie.H01.Adviescollege
import Wetgeving.Rijk.WetVervolgfunctiesBewindspersonen.H01.Advies

/-!
# De wet en de Wet adviescollege rechtspositie politieke ambtsdragers

Hetzelfde college adviseert over de beloning van politieke ambtsdragers en over vervolgfuncties. Beide wetten hebben een lijst van ambten.
-/

namespace Wetgeving.WetVervolgfunctiesBewindspersonen

open WetAdviescollegeRechtspositie (art3_lid3_verhindert art2_lid2_genoemdeWet)

/-- Hoe een ambt uit art. 2 lid 2 heet in de lijst van de Wet adviescollege. Europese ambten staan daar niet in. -/
def Ambt.inWetAdviescollege : Ambt → Option WetAdviescollegeRechtspositie.Functie
  | .lidEuropeesParlement | .lidEuropeseCommissie => none
  | .lidVan .tweedeKamer | .lidVan .eersteKamer => some .kamerlid
  | .lidVan .provincialeStaten => some .statenlid
  | .lidVan .gemeenteraad => some .raadslid
  | .lidVan .eilandsraad => some .eilandsraadslid
  | .lidVan .waterschapsbestuur => some .lidAlgemeenBestuurWaterschap
  | .bewindspersoon => some .bewindspersoon
  | .raadVanState => some .lidRaadVanState
  | .rekenkamer => some .lidRekenkamer
  | .ombudsmanOfSubstituut => some .ombudsmanOfSubstituut
  | .commissarisVanDeKoning => some .commissarisVanDeKoning
  | .gedeputeerde => some .gedeputeerde
  | .burgemeester => some .burgemeester
  | .wethouder => some .wethouder
  | .dagelijksBestuurWaterschap => some .dagelijksBestuurWaterschap
  | .gezaghebber => some .gezaghebber
  | .eilandgedeputeerde => some .eilandgedeputeerde

/-- **Drie ambten zijn voor het adviescollege politieke ambten, maar niet vrijgesteld van advies**: lid van het algemeen bestuur van een waterschap,
gezaghebber en eilandgedeputeerde. Voor elk ander ambt van beide lijsten geldt de vrijstelling. -/
theorem nietVrijgesteld_iff (a : Ambt) : (a.inWetAdviescollege.isSome = true ∧ art2_lid2_uitgezonderd a = false) ↔
    a = .lidVan .waterschapsbestuur ∨ a = .gezaghebber ∨ a = .eilandgedeputeerde := by
  cases a with
  | lidVan o => cases o <;> decide
  | _ => decide

/-- **Een oud-minister kan pas in het college komen als hij er zelf geen advies meer hoeft te vragen.** Beide termijnen duren twee jaar en eindigen op
dezelfde dag, als het ontslag de laatste dag van het ambt was. -/
theorem collegelid_naAfkoelen (ontslag op : Dag) (h : ontslag ≤ op) :
    art3_lid3_verhindert ⟨.bewindspersoon, some ontslag⟩ op = art2_lid1_adviesNodig (.gewezen ontslag) op {} := by
  simp [art3_lid3_verhindert, WetAdviescollegeRechtspositie.art3_lid3_uitgezonderd, art2_lid1_adviesNodig, art1_dienstverband, binnenTweeJaar, h]

/-- **De Wet adviescollege noemt de wet bij een naam die zij niet heeft**: "integriteit en" ontbreekt. -/
theorem wetAdviescollege_oudeNaam : art2_lid2_genoemdeWet ≠ art10_citeertitel := by decide

end Wetgeving.WetVervolgfunctiesBewindspersonen
