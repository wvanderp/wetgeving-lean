import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Overlast
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H4.Milieu

/-!
# Slapen op een openbare plaats: 2:47 naast 4:18 en 4:19

Sinds 19 december 2026 verbiedt 2:47 lid 1 onder c slapen in een voertuig, tent of andere beschutting op een
openbare plaats. Recreatief kamperen was al geregeld in 4:18 en 4:19. Lid 2 van 2:47 noemt die artikelen niet als
uitzondering. Over slapen in een vrachtauto (5:8a), zie `H6.art6_1_slapenInVrachtauto`.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving.APVNissewaard2020

/-- **Bevinding.** Een camperplaats die het college volgens 4:19 heeft aangewezen, is vrij van het kampeerverbod
van 4:18. Is het een openbare plaats, dan verbiedt 2:47 lid 1 onder c er toch te overnachten, hoe rustig de
kampeerder ook is. -/
theorem art2_47_lid1c_ookOpCamperplaats (k : H4.Art4_18_Situatie) (h : H4.art4_19_lid1_uitgezonderd k = true)
    (p : H1.Plaats) (hp : H1.art1_1_openbarePlaats p) (v : H1.Vervoermiddel) (hv : H1.art1_1_voertuig v) :
    H4.art4_18_overtreding k = false ∧
      art2_47_overtreding { plaats := p, slaapplaats := some (.voertuig v), nacht := true } = true := by
  refine ⟨H4.art4_18_uitzonderingen k (by simp [h]), ?_⟩
  simpa using art2_47_slapen p hp (.voertuig v) (by simp [Slaapplaats.genoemd, hv]) true false

end Wetgeving.APVNissewaard2020.H2
