import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak internaten

Bron: Stb. 1987, 211. <https://zoek.officielebekendmakingen.nl/stb-1987-211.html>
-/

namespace Bekendmakingen.HerindelingInternaten1987

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "te belasten met de zorg voor de internaten voor kinderen van binnenschippers en kermisexploitanten". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.internatenSchippers] [.onderwijsWetenschappen] (.bij .welzijnVolksgezondheidCultuur)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingInternaten1987"
  vindplaats := "Stb. 1987, 211"
  url := "https://zoek.officielebekendmakingen.nl/stb-1987-211.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1987, 4, 9⟩
  bekendgemaakt := ⟨1987, 5, 19⟩
  ingang := .op ⟨1987, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.HerindelingInternaten1987
