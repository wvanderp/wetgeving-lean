import Wetgeving.Rijk.Grondwet.H01.SocialeGrondrechten
import Wetgeving.Rijk.Grondwet.H03.Samenstelling
import Wetgeving.Rijk.WetVervolgfunctiesBewindspersonen.H01.Verboden

/-!
# De wet en de Grondwet: vrije keuze van arbeid en het Kamerlidmaatschap
-/

namespace Wetgeving.WetVervolgfunctiesBewindspersonen

/-- Waarop de verboden van art. 3 en 4 steunen: een wet in formele zin. -/
@[artikel "3" 1, artikel "4" 1]
def grondslag : Grondwet.Grondslag := .wet

/-- **Het draaideurverbod beperkt de vrije keuze van arbeid, en mag dat omdat het in een wet staat.** Art. 19 lid 3 Grondwet laat zo'n beperking alleen bij of
krachtens de wet toe. Zonder wettelijke grondslag kan zij een Nederlander niet binden. -/
theorem grondwet19 (g : Gewezen) (op : Dag) (m : Nat) (h : art3_lid1_verboden g op m = true) :
    art3_toegestaan g op m false = false ∧ Grondwet.art19_lid3_beperkingToegestaan true grondslag = true ∧
      Grondwet.art19_lid3_beperkingToegestaan true .geen = false := by
  refine ⟨?_, rfl, rfl⟩
  simp [art3_toegestaan, h]

/-- **Een demissionaire minister die Kamerlid wordt, hoeft geen advies te vragen**, en de Grondwet staat de combinatie toe totdat over het ontslag is beslist.
Een zittende minister hoeft evenmin advies te vragen, maar mag de functies niet combineren. -/
theorem grondwet57 (op : Dag) (g : Grondwet.Grondslag) :
    art2_lid1_adviesNodig .zittend op { ambt := some (.lidVan .tweedeKamer) } = false ∧
      Grondwet.art57_verenigbaar .tweede .minister true false g = true ∧
      Grondwet.art57_verenigbaar .tweede .minister false false g = false := by
  refine ⟨rfl, ?_, ?_⟩ <;> cases g <;> decide

end Wetgeving.WetVervolgfunctiesBewindspersonen
