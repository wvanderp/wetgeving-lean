import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overgang Buitenlandse Inlichtingendienst naar Defensie

Bron: Stb. 1970, 558. <https://wetten.overheid.nl/BWBR0002730/1971-01-01>
-/

namespace Bekendmakingen.OvergangInlichtingendienst1970

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De Buitenlandse Inlichtingendienst gaat van het departement van Algemene Zaken over naar het departement van Defensie". -/
@[artikel "Enig artikel"]
def enig_overgang : List Verandering :=
  [.taken [.buitenlandseInlichtingen] [.algemeneZaken] (.bij .defensie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangInlichtingendienst1970"
  vindplaats := "Stb. 1970, 558"
  url := "https://wetten.overheid.nl/BWBR0002730/1971-01-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1970, 11, 18⟩
  bekendgemaakt := ⟨1970, 12, 8⟩
  ingang := .op ⟨1971, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangInlichtingendienst1970
