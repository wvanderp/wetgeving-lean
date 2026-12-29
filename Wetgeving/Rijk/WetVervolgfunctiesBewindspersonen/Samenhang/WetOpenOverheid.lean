import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage
import Wetgeving.Rijk.WetVervolgfunctiesBewindspersonen.H01.Verboden

/-!
# De wet en de Wet open overheid

Art. 2 lid 12 sluit de stukken rond een verzoek om advies af. Art. 7 van de wet zette die bepaling daarvoor in de bijlage van de Woo.
-/

namespace Wetgeving.WetVervolgfunctiesBewindspersonen

/-- Een stuk uit de adviesprocedure, als informatie waar iemand met de Woo om vraagt. -/
@[artikel "2" 12, artikel "7"]
def Document.voorDeWoo (d : Document) (belangen : List WetOpenOverheid.Belang) : WetOpenOverheid.Passage :=
  { belangen := belangen, bijlagebepaling := art2_lid12_nietOpenbaar d }

/-- **Met een Woo-verzoek krijg je de stukken rond een adviesaanvraag nooit, het advies zelf in beginsel wel**, ook als het nog niet op de website staat.
Voor een advies over een ontheffing geldt hetzelfde. -/
theorem woo_stukkenDicht (l : List WetOpenOverheid.Belang) : (Document.betreffendeHetVerzoek.voorDeWoo l).moetOpenbaar = false ∧
    (Document.advies.voorDeWoo []).moetOpenbaar = true ∧ ontheffingsadvies_lidGeldt 12 = true := by
  refine ⟨rfl, ?_, rfl⟩
  decide

/-- **De bijlage van de Woo noemt de wet bij haar oude naam.** Onder de citeertitel van art. 10 staat er niets; onder de naam zonder "integriteit en" staan
art. 2 lid 12, 3 lid 4 en 4 lid 5. -/
theorem woo_oudeNaam : WetOpenOverheid.bijlageVan art10_citeertitel = [] ∧
    WetOpenOverheid.bijlageVan "Wet regels vervolgfuncties bewindspersonen" = ["de artikelen 2, twaalfde lid, 3, vierde lid, en 4, vijfde lid"] := by
  decide +kernel

end Wetgeving.WetVervolgfunctiesBewindspersonen
