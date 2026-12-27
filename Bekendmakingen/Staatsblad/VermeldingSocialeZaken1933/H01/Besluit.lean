import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de instelling van Sociale Zaken in 1933

Bron: Stb. 1933, 311. <https://resolver.kb.nl/resolve?urn=MMKB08:000181329:mpeg21:a0002>
-/

namespace Bekendmakingen.VermeldingSocialeZaken1933

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "tot instelling van een Departement van Algemeen Bestuur dat den naam zal dragen van Ministerie van Sociale Zaken en tot wijziging van den naam van het Ministerie van Economische Zaken en Arbeid". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .socialeZaken,
   .naamswijziging .economischeZakenArbeid .economischeZaken]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingSocialeZaken1933"
  vindplaats := "Stb. 1933, 311"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000181329:mpeg21:a0002"
  grondslag := .vermelding
  ondertekend := ⟨1933, 6, 8⟩
  bekendgemaakt := ⟨1933, 6, 9⟩
  ingang := .nietBepaald
  veranderingen := enig_instelling

end Bekendmakingen.VermeldingSocialeZaken1933
