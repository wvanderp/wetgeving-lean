import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overdracht van de posterijen naar Verkeer en Waterstaat

Bron: Stb. 1948, I 76. <https://resolver.kb.nl/resolve?urn=MMKB10:001282003:00407>
-/

namespace Bekendmakingen.OvergangPosterijen1948

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "wederom over te dragen aan het Hoofd van het Departement van Verkeer en Waterstaat". -/
@[artikel "enig"]
def enig_posterijen : List Verandering :=
  [.taken [.telecommunicatieEnPost] [.wederopbouwVolkshuisvesting] (.bij .verkeerWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangPosterijen1948"
  vindplaats := "Stb. 1948, I 76"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001282003:00407"
  grondslag := .grondwet 79
  ondertekend := ⟨1948, 2, 27⟩
  bekendgemaakt := ⟨1948, 3, 12⟩
  ingang := .nietBepaald
  veranderingen := enig_posterijen

end Bekendmakingen.OvergangPosterijen1948
