import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Departement van Voedselvoorziening, Landbouw en Visserij

Bron: Stb. 1945, F 218. <https://resolver.kb.nl/resolve?urn=MMKB10:001272003:00331>
-/

namespace Bekendmakingen.NaamswijzigingLandbouw1945

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "gelezen worden de woorden „Landbouw, Visscherij en Voedselvoorziening". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .voedselvoorzieningLandbouwVisserij .landbouwVisserijVoedselvoorziening]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingLandbouw1945"
  vindplaats := "Stb. 1945, F 218"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001272003:00331"
  grondslag := .grondwet 79
  ondertekend := ⟨1945, 10, 6⟩
  bekendgemaakt := ⟨1945, 10, 19⟩
  ingang := .op ⟨1945, 6, 23⟩
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingLandbouw1945
