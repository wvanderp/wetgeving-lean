import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overdracht departementale taak Spoorwegpensioenwet

Bron: Stb. 1993, 619. <https://zoek.officielebekendmakingen.nl/stb-1993-619.html>
-/

namespace Bekendmakingen.OvergangSpoorwegpensioenwet1993

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "over naar de Ministers van Verkeer en Waterstaat en van Financiën". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.spoorwegpensioenen] [.binnenlandseZaken, .financien] (.bij .verkeerWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangSpoorwegpensioenwet1993"
  vindplaats := "Stb. 1993, 619"
  url := "https://zoek.officielebekendmakingen.nl/stb-1993-619.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1993, 7, 30⟩
  bekendgemaakt := ⟨1993, 12, 7⟩
  ingang := .op ⟨1993, 6, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangSpoorwegpensioenwet1993
