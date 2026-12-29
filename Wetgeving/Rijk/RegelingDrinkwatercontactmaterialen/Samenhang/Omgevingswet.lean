import Wetgeving.Rijk.RegelingDrinkwatercontactmaterialen.H02.Materialen
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# De zorgplicht voor drinkwatercontactmaterialen naast het begrip "gebouw" uit de Omgevingswet
-/

namespace Wetgeving.RegelingDrinkwatercontactmaterialen

/-- **De uitzondering van art. 13 lid 3 geldt alleen binnen vier muren en onder een dak.** Op een plaats zonder overdekking of wanden, zoals een
open bassin of een leiding in de grond, is er geen gebouw volgens art. 1.1 Omgevingswet en geldt de zorgplicht volledig. -/
theorem art13_lid3_buitenGebouw (g : Gevolg) (c : Omgevingswet.Constructie) (r : Omgevingswet.Ruimte)
    (h : r.overdekt = false ∨ r.metWandenOmsloten = false) :
    art13_voldaan g (Omgevingswet.art1_1_gebouw c r) = art13_voldaan g false := by
  have : Omgevingswet.art1_1_gebouw c r = false := by rcases h with h | h <;> simp [Omgevingswet.art1_1_gebouw, h]
  rw [this]

/-- In elk gebouw is de leverancier volgens dit artikel vrij, ook als het materiaal de gezondheid schaadt. -/
theorem art13_lid3_inGebouw (g : Gevolg) (c : Omgevingswet.Constructie) (r : Omgevingswet.Ruimte)
    (h : Omgevingswet.art1_1_gebouw c r = true) : art13_voldaan g (Omgevingswet.art1_1_gebouw c r) = true := by
  rw [h]; rfl

end Wetgeving.RegelingDrinkwatercontactmaterialen
