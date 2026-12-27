import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van het besluit tot instelling van het Ministerie van Algemene Zaken van 1937

Bron: Stb. 1937, 140, zoals vermeld in de Nederlandsche Staatscourant van 6 juli 1937. <https://resolver.kb.nl/resolve?urn=MMKB08:000182184:mpeg21:a0002>
-/

namespace Bekendmakingen.VermeldingAlgemeneZaken1937

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "tot instelling van een Departement van Algemeen Bestuur, dat den naam zal dragen van Ministerie van Algemeene Zaken". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .algemeneZaken]

/-- Het besluit als geheel, met zijn datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingAlgemeneZaken1937"
  vindplaats := "Stb. 1937, 140"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000182184:mpeg21:a0002"
  grondslag := .vermelding
  ondertekend := ⟨1937, 7, 3⟩
  bekendgemaakt := ⟨1937, 7, 6⟩
  ingang := .op ⟨1937, 7, 8⟩
  veranderingen := enig_instelling

end Bekendmakingen.VermeldingAlgemeneZaken1937
