import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Landbouw en Visserij in 1935

Bron: Stb. 1935, 517. <https://resolver.kb.nl/resolve?urn=MMKB10:001244004:00303>
-/

namespace Bekendmakingen.InstellingLandbouw1935

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "dat den naam zal dragen van „Ministerie van Landbouw en Visscherij". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .landbouwVisserij,
   .taken [.landbouw, .visserij, .rentambten] [.economischeZaken] (.bij .landbouwVisserij)]

/-- Het besluit: "Den naam van het Ministerie van Economische Zaken te wijzigen in dien van Ministerie van Handel, Nijverheid en Scheepvaart". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .economischeZaken .handelNijverheidScheepvaart]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingLandbouw1935"
  vindplaats := "Stb. 1935, 517"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001244004:00303"
  grondslag := .grondwet 77
  ondertekend := ⟨1935, 8, 21⟩
  bekendgemaakt := ⟨1935, 8, 30⟩
  ingang := .op ⟨1935, 9, 2⟩
  veranderingen := enig_instelling ++ enig_naam

end Bekendmakingen.InstellingLandbouw1935
