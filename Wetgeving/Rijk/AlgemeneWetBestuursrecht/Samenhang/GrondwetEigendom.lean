import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Nadeelcompensatie
import Wetgeving.Rijk.Grondwet.H01.Persoon

/-!
# De Algemene wet bestuursrecht en de Grondwet: schade aan eigendom (art. 4:126)
-/

namespace Wetgeving.Awb

/-- **Art. 4:126 is een geval als bedoeld in art. 14 lid 3 Grondwet.** Krijgt iemand op grond van dat artikel een vergoeding voor een
ingreep in zijn eigendom in het algemeen belang, dan is dat ook een recht in de zin van de Grondwet, bij elke soort ingreep. -/
theorem art4_126_grondwet14 (n : Nadeel) (i : Grondwet.Eigendomsingreep) (h : 0 < n.vergoeding) :
    Grondwet.art14_lid3_vergoeding (fun _ => .wet) i true n.rechtmatigePubliekeTaak = true := by
  cases hr : n.rechtmatigePubliekeTaak with
  | false => simp [art4_126_alleenRechtmatig n hr] at h
  | true => cases i <;> decide

/-- **De Awb vergoedt niet alle schade, en dat mag.** Van 1000 euro schade door een beperking van het eigendom, waarvan 200 euro normaal
maatschappelijk risico is, blijft 800 euro over. Treft de schade de eigenaar niet zwaarder dan anderen, dan krijgt hij niets. Art. 14
lid 3 Grondwet laat dat toe: het spreekt van "tegemoetkoming" en alleen "in de gevallen bij of krachtens de wet bepaald". -/
theorem art4_126_nietAlles :
    let n : Nadeel := { rechtmatigePubliekeTaak := true, schade := 1000, normaalRisico := 200, onevenredigZwaar := true }
    n.vergoeding = 800 ∧ { n with onevenredigZwaar := false }.vergoeding = 0 ∧
      Grondwet.art14_lid3_vergoeding (fun _ => .geen) .uitoefeningBeperkt true true = false := by decide

end Wetgeving.Awb
