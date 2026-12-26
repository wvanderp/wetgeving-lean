import Wetgeving.Rijk.Energiewet.H02.Handelsverbod
import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen

/-!
# Samenhang: het handelsverbod van de Energiewet

Art. 1 onder 3° noemt art. 2.66 Energiewet, in de plaats van art. 86i Elektriciteitswet 1998 en art. 66h Gaswet. Onder 3° beslist het overtreden
voorschrift zelf of het een misdrijf is (art. 2 lid 3).
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Art. 2.66 lid 1 Energiewet als voorschrift. -/
def energiehandelsverbod : Voorschrift := { wet := .energiewet, artikel := nr!"2.66", lid := some 1 }

/-- **Verboden energiehandel is altijd een misdrijf, ook zonder opzet.** Er staat hoogstens twee jaar op, en vier jaar bij een gewoonte. -/
theorem energiehandel_misdrijf (r : Energiewet.Remit) (opzet : Bool) :
    let k := Energiewet.art2_66_lid2_soort r == .misdrijf
    energiehandelsverbod.feitsoort opzet k = some .misdrijf ∧
      art6_maximum energiehandelsverbod opzet false false k = some ⟨.gevangenisstraf, 24, .vierde⟩ ∧
      art6_maximum energiehandelsverbod opzet true false k = some ⟨.gevangenisstraf, 48, .vijfde⟩ := by
  cases r <;> cases opzet <;> decide +kernel

end Wetgeving.WetEconomischeDelicten
