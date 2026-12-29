import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overdracht zorg accountantswetten

Bron: Stb. 2003, 175. <https://zoek.officielebekendmakingen.nl/stb-2003-175.html>
-/

namespace Bekendmakingen.OvergangAccountants2003

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "gaat over naar Onze Minister van Financiën". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.accountants] [.economischeZaken] (.bij .financien)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangAccountants2003"
  vindplaats := "Stb. 2003, 175"
  url := "https://zoek.officielebekendmakingen.nl/stb-2003-175.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2003, 4, 3⟩
  bekendgemaakt := ⟨2003, 5, 1⟩
  ingang := .terugTot ⟨2003, 2, 19⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.OvergangAccountants2003
