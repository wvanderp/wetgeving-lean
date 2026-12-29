import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Waterstaat, Handel en Nijverheid

Bron: Stb. 1877, 194. <https://resolver.kb.nl/resolve?urn=MMKB08:000147931:mpeg21:a0001>
-/

namespace Bekendmakingen.InstellingWaterstaat1877

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "met ingang van heden in te stellen een Departement van algemeen bestuur, dat den naam zal dragen van het Ministerie van Waterstaat, Handel en Nijverheid". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .waterstaatHandelNijverheid,
   .taken [.waterstaatEnVervoer, .handelEnNijverheid] [] (.bij .waterstaatHandelNijverheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingWaterstaat1877"
  vindplaats := "Stb. 1877, 194"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000147931:mpeg21:a0001"
  grondslag := .grondwet 73
  ondertekend := ⟨1877, 11, 6⟩
  bekendgemaakt := ⟨1877, 11, 6⟩
  ingang := .op ⟨1877, 11, 6⟩
  veranderingen := enig_instelling

end Bekendmakingen.InstellingWaterstaat1877
