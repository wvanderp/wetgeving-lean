import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van het besluit over de naam van Waterstaat van 1945

Bron: Stb. F 66, zoals vermeld in de Nederlandsche Staatscourant van 8 juni 1945. <https://resolver.kb.nl/resolve?urn=MMKB08:000182282:mpeg21:a0003>
-/

namespace Bekendmakingen.VermeldingWaterstaat1945

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "houdende wijziging van den naam van het Departement van Waterstaat". -/
@[artikel "enig"]
def enig_waterstaatWederopbouw : List Verandering :=
  [.naamswijziging .waterstaat .waterstaatWederopbouw]

/-- Het besluit als geheel, met zijn datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingWaterstaat1945"
  vindplaats := "Stb. F 66"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000182282:mpeg21:a0003"
  grondslag := .vermelding
  ondertekend := ⟨1945, 5, 7⟩
  bekendgemaakt := ⟨1945, 5, 16⟩
  ingang := .nietBepaald
  veranderingen := enig_waterstaatWederopbouw

end Bekendmakingen.VermeldingWaterstaat1945
