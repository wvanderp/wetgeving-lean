import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling buitenlandse handel

Bron: Stcrt. 2012, 23046. <https://zoek.officielebekendmakingen.nl/stcrt-2012-23046.html>
-/

namespace Bekendmakingen.HerindelingBuitenlandseHandel2012

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van buitenlandse handel, voor zover deze voor 5 november 2012 was opgedragen aan Onze Minister van Economische Zaken, Landbouw en Innovatie". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.buitenlandseHandel] [.economischeZakenLandbouwInnovatie] (.bij .buitenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingBuitenlandseHandel2012"
  vindplaats := "Stcrt. 2012, 23046"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2012-23046.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2012, 11, 5⟩
  bekendgemaakt := ⟨2012, 11, 8⟩
  ingang := .terugTot ⟨2012, 11, 5⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingBuitenlandseHandel2012
