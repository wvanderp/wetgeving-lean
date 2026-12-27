import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de instelling van Landbouw en Visserij in 1940

Bron: Staatscourant van 8 mei 1940. <https://resolver.kb.nl/resolve?urn=MMKB08:000168009:mpeg21:a0002>
-/

namespace Bekendmakingen.VermeldingLandbouw1940

open Wetgeving Wetgeving.Ministeries

/-- Het opschrift van Stb. 1940, 140: "tot instelling van een Departement van Algemeen Bestuur, dat den naam zal dragen van Ministerie van Landbouw en Yissclierij". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .landbouwVisserij,
   .naamswijziging .economischeZaken .handelNijverheidScheepvaart]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingLandbouw1940"
  vindplaats := "Stcrt. 8 mei 1940, over Stb. 1940, 140"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000168009:mpeg21:a0002"
  grondslag := .vermelding
  ondertekend := ⟨1940, 5, 8⟩
  bekendgemaakt := ⟨1940, 5, 8⟩
  ingang := .nietBepaald
  veranderingen := enig_instelling

end Bekendmakingen.VermeldingLandbouw1940
