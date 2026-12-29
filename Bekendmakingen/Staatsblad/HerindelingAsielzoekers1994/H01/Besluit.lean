import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak opvang van asielzoekers

Bron: Stb. 1994, 682. <https://zoek.officielebekendmakingen.nl/stb-1994-682.html>
-/

namespace Bekendmakingen.HerindelingAsielzoekers1994

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "op het terrein van de opvang van asielzoekers". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.opvangAsielzoekers] [.welzijnVolksgezondheidCultuur] (.bij .justitie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingAsielzoekers1994"
  vindplaats := "Stb. 1994, 682"
  url := "https://zoek.officielebekendmakingen.nl/stb-1994-682.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1994, 9, 5⟩
  bekendgemaakt := ⟨1994, 9, 15⟩
  ingang := .terugTot ⟨1994, 8, 22⟩ 1
  veranderingen := enig_overgang

end Bekendmakingen.HerindelingAsielzoekers1994
