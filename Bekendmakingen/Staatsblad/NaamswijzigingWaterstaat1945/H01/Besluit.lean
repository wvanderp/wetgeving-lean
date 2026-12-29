import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Departement van Waterstaat in 1945

Bron: Stb. 1945, F 66. <https://resolver.kb.nl/resolve?urn=MMKB10:001272002:00181>
-/

namespace Bekendmakingen.NaamswijzigingWaterstaat1945

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De naam van het Departement van Waterstaat luidt thans Departement van Waterstaat en van Wederopbouw". -/
@[artikel "1"]
def art1_naam : List Verandering :=
  [.naamswijziging .waterstaat .waterstaatWederopbouw]

/-- Het besluit: "van de technische uitvoering van den wederopbouw des lands behooren tot de zorg van den Minister van Waterstaat en van Wederopbouw". -/
@[artikel "2"]
def art2_wederopbouw : List Verandering :=
  [.taken [.wederopbouw] [] (.bij .waterstaatWederopbouw)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingWaterstaat1945"
  vindplaats := "Stb. 1945, F 66"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001272002:00181"
  grondslag := .nietGenoemd
  ondertekend := ⟨1945, 5, 7⟩
  bekendgemaakt := ⟨1945, 5, 16⟩
  ingang := .op ⟨1945, 5, 17⟩
  veranderingen := art1_naam ++ art2_wederopbouw

end Bekendmakingen.NaamswijzigingWaterstaat1945
