import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Landbouw en Visserij in 1940

Bron: Stb. 1940, 140. <https://resolver.kb.nl/resolve?urn=MMKB10:001265002:00263>
-/

namespace Bekendmakingen.InstellingLandbouw1940

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "dat den naam zal dragen van „Ministerie van Landbouw en Visscherij". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .landbouwVisserij,
   .taken [.landbouw, .visserij, .voedselvoorziening] [.economischeZaken] (.bij .landbouwVisserij)]

/-- Het besluit: "Den naam van het Ministerie van Economische Zaken te wijzigen in dien van Ministerie van Handel, Nijverheid en Scheepvaart". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .economischeZaken .handelNijverheidScheepvaart]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingLandbouw1940"
  vindplaats := "Stb. 1940, 140"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001265002:00263"
  grondslag := .grondwet 79
  ondertekend := ⟨1940, 5, 8⟩
  bekendgemaakt := ⟨1940, 5, 8⟩
  ingang := .op ⟨1940, 5, 9⟩
  veranderingen := enig_instelling ++ enig_naam

end Bekendmakingen.InstellingLandbouw1940
