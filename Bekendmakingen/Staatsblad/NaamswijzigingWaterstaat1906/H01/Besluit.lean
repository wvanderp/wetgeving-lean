import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit ingang naamswijziging Ministerie van Waterstaat, Handel en Nijverheid

Bron: Stb. 1906, 137. <https://resolver.kb.nl/resolve?urn=MMKB08:000175133:mpeg21:a0003>
-/

namespace Bekendmakingen.NaamswijzigingWaterstaat1906

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "de verandering van den naam van het bestaande Ministerie van Waterstaat, Handel en Nijverheid in dien van Waterstaat ingaat op". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .waterstaatHandelNijverheid .waterstaat]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingWaterstaat1906"
  vindplaats := "Stb. 1906, 137"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000175133:mpeg21:a0003"
  grondslag := .eerderBesluit "InstellingLandbouw1905"
  ondertekend := ⟨1906, 6, 25⟩
  bekendgemaakt := ⟨1906, 6, 29⟩
  ingang := .op ⟨1906, 7, 1⟩
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingWaterstaat1906
