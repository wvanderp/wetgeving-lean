import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Winkeltijdenwet.H01.Verboden

/-!
# Winkeltijdenwet en Gemeentewet: wie verleent vrijstelling?
-/

namespace Wetgeving.Winkeltijdenwet

/-- Art. 3 lid 1 sluit aan bij art. 147 lid 1 Gemeentewet: de vrijstelling komt van het orgaan dat
verordeningen vaststelt als de wet niets anders regelt. De ontheffing van lid 2 komt van een ander orgaan. -/
theorem art3_vrijstelling_gemeentewet147 :
    art3_lid1_vrijstellingsorgaan = Gemeentewet.art147_lid1_vaststeller none ∧
    art3_lid2_ontheffingsorgaan ≠ Gemeentewet.art147_lid1_vaststeller none := by decide

end Wetgeving.Winkeltijdenwet
