import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit nadere aanduiding van de taken van Verkeer en Waterstaat

Bron: Stb. 1947, H 90. <https://resolver.kb.nl/resolve?urn=MMKB10:001276003:00053>
-/

namespace Bekendmakingen.OvergangWaterstaat1947

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "de Zuiderzeewerken" en "het Staatsvisschershavenbedrijf te IJmuiden" en "de Noordoostpolderwerken". -/
@[artikel "enig"]
def enig_overdracht : List Verandering :=
  [.taken [.zuiderzeewerken, .afvalwater, .vissershavenIJmuiden] [.wederopbouwVolkshuisvesting] (.bij .verkeerWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangWaterstaat1947"
  vindplaats := "Stb. 1947, H 90"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001276003:00053"
  grondslag := .grondwet 79
  ondertekend := ⟨1947, 3, 14⟩
  bekendgemaakt := ⟨1947, 5, 9⟩
  ingang := .op ⟨1947, 3, 6⟩
  veranderingen := enig_overdracht

end Bekendmakingen.OvergangWaterstaat1947
