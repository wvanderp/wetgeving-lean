import Wetgeving.Rijk.FinancieleVerhoudingswet.H02.SpecifiekeUitkeringen
import Wetgeving.Rijk.Grondwet.H07.Decentraal

/-!
# Financiële-verhoudingswet en Grondwet

Art. 132 lid 6 Grondwet: de wet "regelt" de financiële verhouding van provincies en gemeenten tot het Rijk. Dat woord laat delegatie toe.
-/

namespace Wetgeving.FinancieleVerhoudingswet

/-- Waarop een uitkering steunt, in de woorden van de Grondwet. Een maatregel van bestuur, ministeriële regeling of los besluit steunt op art. 17 van deze wet zelf. -/
def Regelwijze.grondslag : Regelwijze → Grondwet.Grondslag
  | .wet => .wet
  | .krachtensWet | .amvb | .ministerieleRegeling | .geenRegeling => .krachtensWet

/-- **Elke manier om een uitkering te regelen die art. 17 toelaat, past bij de Grondwet**, omdat art. 132 lid 6 delegatie toestaat. Voor gemeentelijke belastingen, in hetzelfde lid, kan alleen de wet
zelf dat. -/
theorem art17_binnenGrondwet (r : Regelwijze) :
    Grondwet.art132_lid6_financieleVerhouding.nageleefd (some r.grondslag) = true ∧
    (Grondwet.art132_lid6_belastingen.nageleefd (some r.grondslag) = true ↔ r = .wet) ∧
    Grondwet.art132_lid6_financieleVerhouding.nageleefd none = false := by cases r <;> decide

end Wetgeving.FinancieleVerhoudingswet
