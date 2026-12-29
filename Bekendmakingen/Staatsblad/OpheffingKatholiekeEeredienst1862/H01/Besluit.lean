import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Departement voor de Zaken der Rooms-Katholieke Eeredienst

Bron: Stb. 1862, 43. <https://resolver.kb.nl/resolve?urn=ddd:010790192:mpeg21:a0001>
-/

namespace Bekendmakingen.OpheffingKatholiekeEeredienst1862

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "opgeheven en het beheer over die zaken aan Onzen Minister van Buitenlandsche Zaken opgedragen". -/
@[artikel "enig"]
def enig_opheffing : List Verandering :=
  [.taken [.eredienstRoomsKatholiek] [.roomsKatholiekeEeredienst] (.bij .buitenlandseZaken),
   .alles [.roomsKatholiekeEeredienst] .buitenlandseZaken,
   .opheffing .roomsKatholiekeEeredienst]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OpheffingKatholiekeEeredienst1862"
  vindplaats := "Stb. 1862, 43"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010790192:mpeg21:a0001"
  grondslag := .hoofdstuk 6
  ondertekend := ⟨1862, 4, 21⟩
  bekendgemaakt := ⟨1862, 4, 27⟩
  ingang := .op ⟨1862, 7, 1⟩
  veranderingen := enig_opheffing

end Bekendmakingen.OpheffingKatholiekeEeredienst1862
