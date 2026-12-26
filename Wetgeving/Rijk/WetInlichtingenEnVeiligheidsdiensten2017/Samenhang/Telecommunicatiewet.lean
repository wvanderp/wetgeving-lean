import Wetgeving.Rijk.Telecommunicatiewet.H13.Medewerking
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Communicatie

/-!
# De Wet op de inlichtingen- en veiligheidsdiensten 2017 en de Telecommunicatiewet: wie moet meewerken

Art. 51, 55 lid 4 en 56 lid 3 Wiv 2017 wijken voor art. 13.2 en 13.4 Telecommunicatiewet. Samen laten zij geen gat.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

open Telecommunicatiewet (medewerkingVerplicht art13_6_lid2_vergoeding)

/-- **Er is altijd precies één plicht.** Een openbare aanbieder moet meewerken volgens de Telecommunicatiewet, een andere aanbieder volgens
de Wiv 2017; nooit volgens allebei. -/
theorem eigenPlicht_sluitAan (openbaar : Bool) (m : Telecommunicatiewet.Medewerking) :
    (medewerkingVerplicht openbaar .veiligheidsdiensten m ^^
      eigenPlichtWiv true (medewerkingVerplicht openbaar .veiligheidsdiensten m)) = true := by
  cases openbaar <;> cases m <;> decide

/-- Voor een tap bij een openbare aanbieder geldt § 3.2.5.6.4 van de Wiv 2017 niet; voor een besloten netwerk wel. -/
theorem art51_openbaar (openbaar : Bool) :
    art51_vanToepassing .tap (medewerkingVerplicht openbaar .veiligheidsdiensten .tap) = !openbaar := by
  cases openbaar <;> decide

/-- **Achterhalen moet alleen een openbare aanbieder, en alleen hij krijgt dat vergoed.** De Wiv 2017 legt daarvoor zelf geen plicht op en
regelt geen vergoeding; art. 13.4 lid 3 en 13.6 lid 2 Telecommunicatiewet wel. -/
theorem achterhalen_alleenOpenbaar (al : Bool) :
    Opdracht.gebruikersgegevensAchterhalen.verplicht al = false ∧ Opdracht.gebruikersgegevensAchterhalen.kostenvergoeding = false ∧
    medewerkingVerplicht true .veiligheidsdiensten .achterhalen = true ∧
    art13_6_lid2_vergoeding true .veiligheidsdiensten .achterhalen = true ∧
    medewerkingVerplicht false .veiligheidsdiensten .achterhalen = false := by cases al <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
