import Wetgeving.Rijk.Grondwet.H01.SocialeGrondrechten
import Wetgeving.Rijk.WetArbeidVreemdelingen.H01.Verbod

/-!
# Het werkverbod van de Wet arbeid vreemdelingen naast art. 19 lid 3 Grondwet

"Het recht van iedere Nederlander op vrije keuze van arbeid wordt erkend, behoudens de beperkingen bij of krachtens de wet gesteld."
-/

namespace Wetgeving.WetArbeidVreemdelingen

/-- **Het werkverbod raakt nooit iemand die art. 19 lid 3 Grondwet beschermt.** Overtreedt een werkgever art. 2, dan werkt er een vreemdeling, en voor hem geldt die waarborg niet; welke grondslag het
verbod heeft, maakt dan niet uit. Voor een Nederlander zou een beperking zonder wet niet mogen. -/
theorem art2_buitenGrondwet19 (v : Vreemdelingenwet2000.Verblijf) (d : Dag) (a : Arbeid) (g : Grondwet.Grondslag) (h : art2_lid1_overtreding v d a = true) :
    Grondwet.art19_lid3_beperkingToegestaan (v.status == .nederlander) g = true ∧ Grondwet.art19_lid3_beperkingToegestaan true .geen = false := by
  refine ⟨?_, rfl⟩
  simp only [art2_lid1_overtreding, Bool.and_eq_true] at h
  have hs := h.1.1.1.1
  cases hv : v.status <;> simp_all [Vreemdelingenwet2000.art1_vreemdeling, Grondwet.art19_lid3_beperkingToegestaan]

end Wetgeving.WetArbeidVreemdelingen
