import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van het besluit over Economische Zaken van 1937

Bron: Stb. 1937, 141, zoals vermeld in de Nederlandsche Staatscourant van 13 juli 1937. <https://resolver.kb.nl/resolve?urn=MMKB08:000182195:mpeg21:a0002>
-/

namespace Bekendmakingen.VermeldingEconomischeZaken1937

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "tot opheffing van het Ministerie van Landbouw en Visscherij en tot wijziging van den naam van het Ministerie van Handel, Nijverheid en Scheepvaart". -/
@[artikel "enig"]
def enig_economischeZaken : List Verandering :=
  [.opheffing .landbouwVisserij,
   .naamswijziging .handelNijverheidScheepvaart .economischeZaken]

/-- Het besluit als geheel, met zijn datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingEconomischeZaken1937"
  vindplaats := "Stb. 1937, 141"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000182195:mpeg21:a0002"
  grondslag := .vermelding
  ondertekend := ⟨1937, 7, 9⟩
  bekendgemaakt := ⟨1937, 7, 13⟩
  ingang := .op ⟨1937, 7, 15⟩
  veranderingen := enig_economischeZaken

end Bekendmakingen.VermeldingEconomischeZaken1937
