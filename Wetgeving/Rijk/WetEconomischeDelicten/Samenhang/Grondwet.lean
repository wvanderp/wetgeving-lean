import Wetgeving.Rijk.Grondwet.H05.Wetgeving
import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen

/-!
# De Wet op de economische delicten naast art. 89 Grondwet

Een algemene maatregel van bestuur mag voorschriften geven waar straf op staat, maar "de wet bepaalt de op te leggen straffen" (art. 89 lid 2). Bij veel besluiten doet art. 6 van deze wet dat.
-/

namespace Wetgeving.WetEconomischeDelicten

/-- **Het besluit zegt wat niet mag, deze wet zegt wat erop staat.** Zonder wettelijke basis voor het voorschrift gaat dat niet, en het besluit kan de straf ook niet zelf bepalen. Welk voorschrift het ook is:
het maximum van de vrijheidsstraf in art. 6 lid 1 ligt tussen zes maanden en zes jaar. -/
theorem art6_volgensGrondwet89 (c : Categorie) (o g k : Bool) (b : Grondwet.Grondslag) :
    Grondwet.art89_geldig ⟨true, true, true, b, .wet⟩ = Grondwet.bijOfKrachtensDeWet b ∧ Grondwet.art89_geldig ⟨true, true, true, .krachtensWet, .krachtensWet⟩ = false ∧
      6 ≤ (art6_lid1 c o g k).maanden ∧ (art6_lid1 c o g k).maanden ≤ 72 := by
  refine ⟨by cases b <;> rfl, rfl, ?_⟩
  unfold art6_lid1
  split <;> (try split) <;> decide

end Wetgeving.WetEconomischeDelicten
