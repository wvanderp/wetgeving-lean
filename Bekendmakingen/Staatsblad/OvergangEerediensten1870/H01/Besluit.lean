import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit behandeling der zaken betreffende de Eerediensten

Bron: Stb. 1870, 173. <https://resolver.kb.nl/resolve?urn=MMKB08:000148640:mpeg21:a0001>
-/

namespace Bekendmakingen.OvergangEerediensten1870

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: hoofdstuk 6 van de Grondwet behalve artikel 168 aan "Onzen Minister van Justitie", artikel 168 en de geldmiddelen aan "Onzen Minister van Financien", en de erediensten in de koloniën aan "Onzen Minister van Koloniën". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.toezichtKerkgenootschappen] [] (.bij .justitie),
   .taken [.geldzakenEerediensten] [] (.bij .financien),
   .taken [.eerediensteninKolonien] [] (.bij .kolonien)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangEerediensten1870"
  vindplaats := "Stb. 1870, 173"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000148640:mpeg21:a0001"
  grondslag := .grondwet 73
  ondertekend := ⟨1870, 10, 29⟩
  bekendgemaakt := ⟨1870, 11, 1⟩
  ingang := .op ⟨1871, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangEerediensten1870
