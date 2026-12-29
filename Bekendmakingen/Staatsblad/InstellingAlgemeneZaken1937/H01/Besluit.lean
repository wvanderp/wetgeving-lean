import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Algemene Zaken in 1937

Bron: Stb. 1937, 140. <https://resolver.kb.nl/resolve?urn=MMKB10:001253002:00009>
-/

namespace Bekendmakingen.InstellingAlgemeneZaken1937

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "dat den naam zal dragen van „Ministerie van Algemeene Zaken". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .algemeneZaken,
   .taken [.begrotingHoofdstukI, .hogeColleges, .adelEnRidderorden, .regeringspersdienst] [] (.bij .algemeneZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingAlgemeneZaken1937"
  vindplaats := "Stb. 1937, 140"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001253002:00009"
  grondslag := .grondwet 77
  ondertekend := ⟨1937, 7, 3⟩
  bekendgemaakt := ⟨1937, 7, 6⟩
  ingang := .op ⟨1937, 7, 8⟩
  veranderingen := enig_instelling

end Bekendmakingen.InstellingAlgemeneZaken1937
