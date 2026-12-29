import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overgang dienst van het Kadaster naar Volkshuisvesting en Ruimtelijke Ordening

Bron: Stb. 1973, 272. <https://wetten.overheid.nl/BWBR0002885/1973-06-21>
-/

namespace Bekendmakingen.OvergangKadaster1973

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "van het departement van Financiën over naar het departement van Volkshuisvesting en Ruimtelijke Ordening". -/
@[artikel "Enig"]
def enig_overgang : List Verandering :=
  [.taken [.kadaster] [.financien] (.bij .volkshuisvestingRuimtelijkeOrdening)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangKadaster1973"
  vindplaats := "Stb. 1973, 272"
  url := "https://wetten.overheid.nl/BWBR0002885/1973-06-21"
  grondslag := .grondwet 86
  ondertekend := ⟨1973, 6, 4⟩
  bekendgemaakt := ⟨1973, 6, 21⟩
  ingang := .op ⟨1973, 6, 4⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangKadaster1973
