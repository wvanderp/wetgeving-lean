import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking
import Wetgeving.Rijk.Grondwet.H05.Wetgeving

/-!
# De Bekendmakingswet en de Grondwet: het Staatsblad (art. 4)
-/

namespace Wetgeving.Bekendmakingswet

/-- **Zonder Staatsblad treedt geen wet in werking.** Art. 88 en 89 lid 3 Grondwet verplichten de wetgever de bekendmaking te regelen;
art. 4 Bekendmakingswet doet dat. Een wet of amvb die alleen in een ander blad staat, zoals de Staatscourant, is niet bekendgemaakt en
kan volgens de Grondwet dus op geen enkele dag in werking treden. -/
theorem art4_grondwet88 (l : Lichaam) (p : Plaatsing) (dag : Dag) :
    Grondwet.art88_89_regeling.nageleefd none = false ∧ Grondwet.art88_89_regeling.nageleefd (some .wet) = true ∧
      (Grondwet.art88_89_inwerkingMogelijk (if art6_bekendgemaakt l .wetOfAmvb p then some p.datum else none) dag = true ↔
        p.blad = art4_5_6_voorgeschrevenBlad .rijk .wetOfAmvb ∧ p.blad = .staatsblad ∧ p.datum ≤ dag) := by
  refine ⟨by decide, by decide, ?_⟩
  by_cases hb : p.blad = .staatsblad <;>
    simp [Grondwet.art88_89_inwerkingMogelijk, art6_bekendgemaakt, art4_5_6_voorgeschrevenBlad, hb]

end Wetgeving.Bekendmakingswet
