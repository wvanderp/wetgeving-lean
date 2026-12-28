import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Departement voor de Zaken der Hervormde en andere Eerediensten in 1868

Bron: Stb. 1868, 115. <https://resolver.kb.nl/resolve?urn=MMKB10:001081002:00474>
-/

namespace Bekendmakingen.OpheffingHervormdeEerediensten1868

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "te rekenen van 1 September aanstaande" wordt het departement opgeheven en het beheer van die zaken aan de Minister van Financiën "opgedragen". -/
@[artikel "enig"]
def enig_opheffing : List Verandering :=
  [.taken [.eredienstHervormd] [.hervormdeEerediensten] (.bij .financien),
   .alles [.hervormdeEerediensten] .financien,
   .opheffing .hervormdeEerediensten]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OpheffingHervormdeEerediensten1868"
  vindplaats := "Stb. 1868, 115"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001081002:00474"
  grondslag := .grondwet 73
  ondertekend := ⟨1868, 7, 29⟩
  bekendgemaakt := ⟨1868, 8, 6⟩
  ingang := .op ⟨1868, 9, 1⟩
  veranderingen := enig_opheffing

end Bekendmakingen.OpheffingHervormdeEerediensten1868
