import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit wijziging taakverdeling departement van Defensie en Algemene Zaken

Bron: Stb. 1972, 438. <https://wetten.overheid.nl/BWBR0002834/1972-09-01>
-/

namespace Bekendmakingen.OvergangInlichtingendienst1972

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "gaat van het departement van Defensie over naar het departement van Algemene Zaken". -/
@[artikel "onbenoemd"]
def enig_overgang : List Verandering :=
  [.taken [.buitenlandseInlichtingen] [.defensie] (.bij .algemeneZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangInlichtingendienst1972"
  vindplaats := "Stb. 1972, 438"
  url := "https://wetten.overheid.nl/BWBR0002834/1972-09-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1972, 8, 5⟩
  bekendgemaakt := ⟨1972, 8, 25⟩
  ingang := .op ⟨1972, 9, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangInlichtingendienst1972
