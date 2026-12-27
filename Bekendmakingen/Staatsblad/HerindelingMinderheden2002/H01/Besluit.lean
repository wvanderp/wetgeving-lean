import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak coördinatie integratiebeleid minderheden

Bron: Stb. 2002, 418. <https://zoek.officielebekendmakingen.nl/stb-2002-418.html>
-/

namespace Bekendmakingen.HerindelingMinderheden2002

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "belast met de coördinatie integratiebeleid minderheden". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.coordinatieMinderheden] [.binnenlandseZakenKoninkrijksrelaties] (.bij .justitie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingMinderheden2002"
  vindplaats := "Stb. 2002, 418"
  url := "https://zoek.officielebekendmakingen.nl/stb-2002-418.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2002, 7, 22⟩
  bekendgemaakt := ⟨2002, 8, 8⟩
  ingang := .terugTot ⟨2002, 7, 22⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingMinderheden2002
