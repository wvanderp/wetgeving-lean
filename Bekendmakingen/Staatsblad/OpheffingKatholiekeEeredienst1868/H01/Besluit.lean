import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Departement voor de Zaken der Rooms-Katholieke Eeredienst in 1868

Bron: Stb. 1868, 116. <https://resolver.kb.nl/resolve?urn=MMKB10:001081002:00478>
-/

namespace Bekendmakingen.OpheffingKatholiekeEeredienst1868

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "opgeheven en het beheer van die zaken aan Onzen Minister van Justitie" en "opgedragen". -/
@[artikel "enig"]
def enig_opheffing : List Verandering :=
  [.taken [.eredienstRoomsKatholiek] [.roomsKatholiekeEeredienst] (.bij .justitie),
   .alles [.roomsKatholiekeEeredienst] .justitie,
   .opheffing .roomsKatholiekeEeredienst]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OpheffingKatholiekeEeredienst1868"
  vindplaats := "Stb. 1868, 116"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001081002:00478"
  grondslag := .grondwet 73
  ondertekend := ⟨1868, 7, 29⟩
  bekendgemaakt := ⟨1868, 8, 6⟩
  ingang := .op ⟨1868, 9, 1⟩
  veranderingen := enig_opheffing

end Bekendmakingen.OpheffingKatholiekeEeredienst1868
