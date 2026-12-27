import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Departement voor de Zaken der Hervormde en andere Eerediensten

Bron: Stb. 1868, 1. <https://resolver.kb.nl/resolve?urn=ddd:010782376:mpeg21:a0001>
-/

namespace Bekendmakingen.InstellingHervormdeEerediensten1868

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "wordt een Ministerieel Departement voor de zaken der Hervormde en andere eerediensten, behalve die der Roomsch-katholijke, ingesteld" en "de afzonderlijke administratie der genoemde Eerediensten wordt bij dat Departement overgebragt". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .hervormdeEerediensten,
   .taken [.eredienstHervormd] [] (.bij .hervormdeEerediensten)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingHervormdeEerediensten1868"
  vindplaats := "Stb. 1868, 1"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010782376:mpeg21:a0001"
  grondslag := .grondwet 73
  ondertekend := ⟨1868, 1, 2⟩
  bekendgemaakt := ⟨1868, 1, 2⟩
  ingang := .op ⟨1868, 1, 15⟩
  veranderingen := enig_instelling

end Bekendmakingen.InstellingHervormdeEerediensten1868
