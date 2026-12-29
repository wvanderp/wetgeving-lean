import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Algemene Zaken

Bron: Stb. 1947, H 346. <https://wetten.overheid.nl/BWBR0002033/1947-10-13>
-/

namespace Bekendmakingen.InstellingAlgemeneZaken1947

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "de zorg op te dragen voor de zaken betreffende het algemeen Regeringsbeleid van het Koninkrijk". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .algemeneZaken,
   .taken [.algemeenRegeringsbeleid] [] (.bij .algemeneZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingAlgemeneZaken1947"
  vindplaats := "Stb. 1947, H 346"
  url := "https://wetten.overheid.nl/BWBR0002033/1947-10-13"
  grondslag := .grondwet 79
  ondertekend := ⟨1947, 10, 11⟩
  bekendgemaakt := ⟨1947, 10, 13⟩
  ingang := .op ⟨1947, 10, 13⟩
  veranderingen := enig_instelling

end Bekendmakingen.InstellingAlgemeneZaken1947
