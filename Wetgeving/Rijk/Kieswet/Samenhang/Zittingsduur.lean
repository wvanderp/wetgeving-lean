import Wetgeving.Rijk.Grondwet.H03.Samenstelling
import Wetgeving.Rijk.Kieswet.HC.Zittingsduur

/-!
# De zittingsduur na een ontbinding: Kieswet en Grondwet

Art. 64 lid 4 Grondwet begrenst hoe lang een na ontbinding gekozen kamer mag zitten. De Kieswet rekent de dag van aftreden uit.
-/

namespace Wetgeving.Kieswet

open Wetgeving.Kalender

/-- **De nieuwe Eerste Kamer zit nooit langer dan de oude zou hebben gezeten.** Art. Q 2 lid 3 geeft precies het einde dat art. 64 lid 4
Grondwet voorschrijft, zolang de nieuwe kamer vóór dat einde samenkomt. -/
theorem art_Q2_grondwet64 (o : Grondwet.Ontbinding) (oudEinde gewoon : Dag) (hk : o.kamer = .eerste) (hs : o.samenkomst < oudEinde) :
    Grondwet.art64_lid4_eindeToegestaan o oudEinde (art_Q2_lid3_aftreden o.samenkomst oudEinde gewoon) = true := by
  simp [Grondwet.art64_lid4_eindeToegestaan, art_Q2_lid3_aftreden, hk, hs]

/-- Elke dag van 2023 tot en met 2026 als zitting van het centraal stembureau: een volle ronde van gewone en schrikkeljaren. -/
def zittingsdagen : List Dag := (List.range 1461).map (Datum.nr ⟨2023, 1, 1⟩ + ·)

/-- **Een Tweede Kamer die na ontbinding is gekozen, blijft binnen de vijf jaar van art. 64 lid 4 Grondwet**, ook als zij op de vroegst
denkbare dag samenkomt: die van de uitslag zelf. Nagerekend voor elke zitting in `zittingsdagen`. Zonder art. C 2 lid 2 zou dat misgaan:
wie de eerstvolgende aftreeddag na vier jaar neemt, komt met de verschuiving naar mei van art. C 3 lid 1 boven de vijf jaar uit. -/
theorem art_C2_grondwet64 : zittingsdagen.all (fun d =>
    Grondwet.art64_lid4_eindeToegestaan ⟨.tweede, d, d⟩ 0 (art_C2_C3_aftreden d)) = true ∧
    zittingsdagen.any (fun d =>
      !Grondwet.art64_lid4_eindeToegestaan ⟨.tweede, d, d⟩ 0 (art_C3_lid1_aftreden (eersteAftreedjaar (jarenLater d 4)))) = true := by
  decide +kernel

end Wetgeving.Kieswet
