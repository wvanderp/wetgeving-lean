import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit beheer over de Zaken der Hervormde en andere Eerediensten naar Financiën

Bron: Stb. 1866, 85. <https://resolver.kb.nl/resolve?urn=ddd:010782344:mpeg21:a0001>
-/

namespace Bekendmakingen.OvergangHervormdeEerediensten1866

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Te rekenen van heden wordt het beheer over de Zaken der Hervormde en andere Eerediensten, behalve die der Roomsch-katholijke , opgedragen aan Onzen Minister van Finantien". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.eredienstHervormd] [.justitie] (.bij .financien)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangHervormdeEerediensten1866"
  vindplaats := "Stb. 1866, 85"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010782344:mpeg21:a0001"
  grondslag := .nietGenoemd
  ondertekend := ⟨1866, 6, 1⟩
  bekendgemaakt := ⟨1866, 6, 2⟩
  ingang := .op ⟨1866, 6, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangHervormdeEerediensten1866
