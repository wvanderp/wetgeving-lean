import Wetgeving.Rijk.Alcoholwet.H01.Vergunning

/-!
# APV 2:34b en art. 4 Alcoholwet

Art. 4 lid 3 Alcoholwet schrijft voor welke onderwerpen de verordening regelt.
-/

namespace Wetgeving.APVNissewaard2020.Samenloop

open Wetgeving.Alcoholwet

/-- APV 2:34b regelt alle drie: leden 1–4 (tijden) en leden 5–6 (beide soorten bijeenkomst). -/
def apv2_34b_onderwerpen : List Art4_Lid3_Onderwerp :=
  [.schenktijden, .persoonlijkeBijeenkomsten, .bijeenkomstenVoorBuitenstaanders]

theorem art4_lid3_apv2_34b : art4_lid3_volledig apv2_34b_onderwerpen = true := by decide

end Wetgeving.APVNissewaard2020.Samenloop
