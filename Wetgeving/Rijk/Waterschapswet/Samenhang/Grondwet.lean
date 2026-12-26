import Wetgeving.Rijk.Gemeentewet.Samenhang.Grondwet
import Wetgeving.Rijk.Waterschapswet.H04.Vergadering

/-!
# De Waterschapswet binnen art. 133 van de Grondwet

Elke stelling rekent met het artikel uit de Waterschapswet én met dat uit de Grondwet. Wat deze wet zelf regelt, heeft voor de Grondwet de grondslag `.wet` (`Gemeentewet.zelfGeregeld`).
-/

namespace Wetgeving.Waterschapswet

open Gemeentewet (zelfGeregeld)

/-- **Een waterschap komt van de provincie, tenzij de wet het anders regelt**: art. 2 geeft provinciale staten precies de rol van art. 133 lid 1 Grondwet. Alleen als de regering volgens art. 7 of 9 mag voorzien, wijkt de wet daarvan af. -/
theorem art2_grondwet133 (vorm mag : Bool) : (Grondwet.instelling .waterschap).toegestaan .krachtensWet = true ∧ Grondwet.art133_lid1_doorProvincie .geen = true ∧ art2_bevoegdGenomen .provincialeStaten vorm mag = vorm ∧
    (art2_bevoegdGenomen .regering vorm mag = true → Grondwet.art133_lid1_doorProvincie (if mag then .wet else .geen) = false) := by cases vorm <;> cases mag <;> decide

/-- **Dat een waterschap in het openbaar vergadert, moet de wet regelen** (art. 133 lid 2 Grondwet), en art. 35 doet dat zelf: besloten kan alleen nadat de deuren op een wettelijke grond zijn gesloten. -/
theorem art35_grondwet133 (g v : Nat) (z b : Bool) (h : art35_besloten (art35_lid2_deurenDicht g v z) b = true) : Grondwet.art133_134_regeling.nageleefd (zelfGeregeld (art35_besloten (art35_lid2_deurenDicht g v z) b)) = true ∧ Grondwet.art133_134_regeling.nageleefd none = false ∧
    b = true ∧ (0 < v ∧ g ≤ 5 * v ∨ z = true) := by
  refine ⟨by rw [h]; decide, by decide, ?_⟩
  simp only [art35_besloten, art35_lid2_deurenDicht, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2, h.1.imp And.symm id⟩

end Wetgeving.Waterschapswet
