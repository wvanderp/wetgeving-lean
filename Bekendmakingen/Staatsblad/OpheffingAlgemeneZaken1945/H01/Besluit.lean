import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Departement van Algemeene Zaken

Bron: Stb. 1945, F 11, zoals afgedrukt in de Nederlandsche Staatscourant. <https://resolver.kb.nl/resolve?urn=MMKB08:000182631:mpeg21:a0004>
-/

namespace Bekendmakingen.OpheffingAlgemeneZaken1945

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: de werkzaamheden worden "overgenomen door het Departement van Binnenlandsche Zaken" en "wordt het Departement van Algemeene Zaken opgeheven". -/
@[artikel "enig"]
def enig_opheffing : List Verandering :=
  [.alles [.algemeneZaken] .binnenlandseZaken,
   .opheffing .algemeneZaken]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OpheffingAlgemeneZaken1945"
  vindplaats := "Stb. 1945, F 11"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000182631:mpeg21:a0004"
  grondslag := .grondwet 79
  ondertekend := ⟨1945, 2, 23⟩
  bekendgemaakt := ⟨1945, 2, 27⟩
  ingang := .op ⟨1945, 2, 23⟩
  veranderingen := enig_opheffing

end Bekendmakingen.OpheffingAlgemeneZaken1945
