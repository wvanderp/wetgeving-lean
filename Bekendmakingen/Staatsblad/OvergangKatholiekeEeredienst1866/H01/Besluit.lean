import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overgang van de Zaken der Rooms-Katholieke Eeredienst naar Justitie

Bron: Stb. 1866, 86. <https://resolver.kb.nl/resolve?urn=ddd:010782344:mpeg21:a0001>
-/

namespace Bekendmakingen.OvergangKatholiekeEeredienst1866

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "wordt het beheer over de Zaken der Roomschkatholijke Eeredienst opgedragen aan Onzen Minister van Justitie". -/
@[artikel "enig"]
def enig_overdracht : List Verandering :=
  [.taken [.eredienstRoomsKatholiek] [.buitenlandseZaken] (.bij .justitie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangKatholiekeEeredienst1866"
  vindplaats := "Stb. 1866, 86"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010782344:mpeg21:a0001"
  grondslag := .nietGenoemd
  ondertekend := ⟨1866, 6, 1⟩
  bekendgemaakt := ⟨1866, 6, 2⟩
  ingang := .op ⟨1866, 6, 1⟩
  veranderingen := enig_overdracht

end Bekendmakingen.OvergangKatholiekeEeredienst1866
