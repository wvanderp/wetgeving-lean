import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van het besluit over de naam van Openbare Werken van 1945

Bron: Stb. F 151, zoals vermeld in de Nederlandsche Staatscourant van 3 september 1945. <https://resolver.kb.nl/resolve?urn=MMKB08:000182344:mpeg21:a0002>
-/

namespace Bekendmakingen.VermeldingOpenbareWerken1945

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "houdende nadere vaststelling van den naam van het Ministerie van Openbare Werken". -/
@[artikel "enig"]
def enig_openbareWerken : List Verandering :=
  [.naamswijziging .openbareWerken .openbareWerkenWederopbouw]

/-- Het besluit als geheel, met zijn datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingOpenbareWerken1945"
  vindplaats := "Stb. F 151"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000182344:mpeg21:a0002"
  grondslag := .vermelding
  ondertekend := ⟨1945, 8, 16⟩
  bekendgemaakt := ⟨1945, 8, 31⟩
  ingang := .nietBepaald
  veranderingen := enig_openbareWerken

end Bekendmakingen.VermeldingOpenbareWerken1945
