import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Departement voor de Zaken der Rooms-Katholieke Eeredienst

Bron: Stb. 1868, 2. <https://resolver.kb.nl/resolve?urn=ddd:010782376:mpeg21:a0001>
-/

namespace Bekendmakingen.InstellingKatholiekeEeredienst1868

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "wordt een Ministerieel Departement voor de Zaken der Roomsch-katholijke Eeredienst ingesteld". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .roomsKatholiekeEeredienst,
   .taken [.eredienstRoomsKatholiek] [.justitie] (.bij .roomsKatholiekeEeredienst)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingKatholiekeEeredienst1868"
  vindplaats := "Stb. 1868, 2"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010782376:mpeg21:a0001"
  grondslag := .grondwet 73
  ondertekend := ⟨1868, 1, 2⟩
  bekendgemaakt := ⟨1868, 1, 2⟩
  ingang := .op ⟨1868, 1, 15⟩
  veranderingen := enig_instelling

end Bekendmakingen.InstellingKatholiekeEeredienst1868
