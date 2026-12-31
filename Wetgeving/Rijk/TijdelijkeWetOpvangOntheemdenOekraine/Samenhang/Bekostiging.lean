import Wetgeving.Rijk.RegelingTijdelijkeBekostigingOpvang.H01.Bekostiging
import Wetgeving.Rijk.TijdelijkeWetOpvangOntheemdenOekraine.H01.Opvangtaak

/-! # De looptijd van de wet en die van de Regeling tijdelijke bekostiging opvang en huisvesting gemeenten (art. 4 en 10) -/

namespace Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine

/-- **Bevinding: de bekostigingsregeling loopt door tot na het laatst mogelijke einde van de wet.** Zij berust voor ontheemden op art. 4 en geldt tot en met
3 maart 2030. Komt er geen nieuwe Europese verlenging, dan is de wet uiterlijk op 5 maart 2029 vervallen. -/
theorem art4_regelingOverleeftWet :
    RegelingTijdelijkeBekostigingOpvang.art13_looptijd.geldtOp ⟨2030, 3, 3⟩ = true ∧
    RegelingTijdelijkeBekostigingOpvang.art13_looptijd.geldtOp ⟨2030, 3, 4⟩ = false ∧
    art10_lid2_uitersteVerval UitvoeringsbesluitTijdelijkeBescherming.laatsteDag + 363 = Datum.nr ⟨2030, 3, 3⟩ ∧
    RegelingTijdelijkeBekostigingOpvang.art13_looptijd.geldtOp ⟨2026, 6, 30⟩ = false ∧
    RegelingTijdelijkeBekostigingOpvang.art13_looptijd.geldtOp ⟨2026, 7, 1⟩ = true := by decide +kernel

end Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine
