import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de instelling van Landbouw en Visserij in 1935

Bron: Staatscourant van 29 oktober 1935. <https://resolver.kb.nl/resolve?urn=MMKB08:000163693:mpeg21:a0002>
-/

namespace Bekendmakingen.VermeldingLandbouw1935

open Wetgeving Wetgeving.Ministeries

/-- Het opschrift van Stb. 1935, 517: "tot instelling van een Departement van Algemeen Bestuur, dat den naam zal dragen van Ministerie van Landbouw en Visscherij en tot wijziging van den naam van het Ministerie van Economische Zaken". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .landbouwVisserij,
   .naamswijziging .economischeZaken .handelNijverheidScheepvaart]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingLandbouw1935"
  vindplaats := "Stcrt. 29 oktober 1935, over Stb. 1935, 517"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000163693:mpeg21:a0002"
  grondslag := .vermelding
  ondertekend := ⟨1935, 8, 21⟩
  bekendgemaakt := ⟨1935, 10, 29⟩
  ingang := .nietBepaald
  veranderingen := enig_instelling

end Bekendmakingen.VermeldingLandbouw1935
