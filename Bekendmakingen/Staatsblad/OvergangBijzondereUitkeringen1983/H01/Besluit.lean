import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Bureau Bijzondere Uitkeringen van Financiën

Bron: Stb. 1983, 725. <https://zoek.officielebekendmakingen.nl/stb-1983-725.html>
-/

namespace Bekendmakingen.OvergangBijzondereUitkeringen1983

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "overgedragen aan het departement van Onderwijs en Wetenschappen". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.bijzondereUitkeringen] [.financien] (.bij .onderwijsWetenschappen)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangBijzondereUitkeringen1983"
  vindplaats := "Stb. 1983, 725"
  url := "https://zoek.officielebekendmakingen.nl/stb-1983-725.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1983, 12, 30⟩
  bekendgemaakt := ⟨1984, 1, 26⟩
  ingang := .terugTot ⟨1983, 2, 1⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.OvergangBijzondereUitkeringen1983
