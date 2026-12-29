import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak recuperatie van kunstvoorwerpen

Bron: Stb. 1988, 233. <https://zoek.officielebekendmakingen.nl/stb-1988-233.html>
-/

namespace Bekendmakingen.HerindelingRecuperatie1988

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "te belasten met de recuperatie van tijdens de Tweede Wereldoorlog uit Nederland weggevoerde kunstvoorwerpen". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.recuperatieKunst] [.financien] (.bij .welzijnVolksgezondheidCultuur)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingRecuperatie1988"
  vindplaats := "Stb. 1988, 233"
  url := "https://zoek.officielebekendmakingen.nl/stb-1988-233.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1988, 4, 20⟩
  bekendgemaakt := ⟨1988, 5, 31⟩
  ingang := .op ⟨1988, 5, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.HerindelingRecuperatie1988
