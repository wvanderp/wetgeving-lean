import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Ministerie van Openbare Werken

Bron: Stb. 1945, F 151. <https://resolver.kb.nl/resolve?urn=MMKB10:001272003:00093>
-/

namespace Bekendmakingen.NaamswijzigingOpenbareWerken1945

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De naam van het Ministerie van Openbare Werken luidt thans Ministerie van Openbare Werken en Wederopbouw". -/
@[artikel "1"]
def art1_naam : List Verandering :=
  [.naamswijziging .openbareWerken .openbareWerkenWederopbouw]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingOpenbareWerken1945"
  vindplaats := "Stb. 1945, F 151"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001272003:00093"
  grondslag := .nietGenoemd
  ondertekend := ⟨1945, 8, 16⟩
  bekendgemaakt := ⟨1945, 8, 31⟩
  ingang := .op ⟨1945, 9, 1⟩
  veranderingen := art1_naam

end Bekendmakingen.NaamswijzigingOpenbareWerken1945
