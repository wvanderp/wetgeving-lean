import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Departement van Koloniën

Bron: Stb. 1945, F 12. <https://resolver.kb.nl/resolve?urn=MMKB08:000182631:mpeg21:a0004>
-/

namespace Bekendmakingen.NaamswijzigingKolonien1945

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Met ingang van 23 Februari 1945 wordt de naam van het Departement van Koloniën gewijzigd in dien van: Departement van Overzeesche Gebiedsdeelen". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .kolonien .overzeeseGebiedsdelen]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingKolonien1945"
  vindplaats := "Stb. 1945, F 12"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000182631:mpeg21:a0004"
  grondslag := .grondwet 79
  ondertekend := ⟨1945, 2, 23⟩
  bekendgemaakt := ⟨1945, 2, 27⟩
  ingang := .op ⟨1945, 2, 23⟩
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingKolonien1945
