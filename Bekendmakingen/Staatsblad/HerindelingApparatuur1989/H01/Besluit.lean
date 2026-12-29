import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak veiligheid van apparatuur

Bron: Stb. 1989, 331. <https://zoek.officielebekendmakingen.nl/stb-1989-331.html>
-/

namespace Bekendmakingen.HerindelingApparatuur1989

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "bij het gebruik waarvan elektriciteit of gas wordt gebezigd". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.veiligheidApparatuur] [.economischeZaken] (.bij .welzijnVolksgezondheidCultuur)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingApparatuur1989"
  vindplaats := "Stb. 1989, 331"
  url := "https://zoek.officielebekendmakingen.nl/stb-1989-331.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1989, 7, 20⟩
  bekendgemaakt := ⟨1989, 8, 22⟩
  ingang := .op ⟨1989, 11, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.HerindelingApparatuur1989
