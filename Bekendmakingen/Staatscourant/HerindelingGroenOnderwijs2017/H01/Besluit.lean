import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling met betrekking tot het groen onderwijs

Bron: Stcrt. 2017, 62726. <https://zoek.officielebekendmakingen.nl/stcrt-2017-62726.html>
-/

namespace Bekendmakingen.HerindelingGroenOnderwijs2017

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van het groen onderwijs". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.groenOnderwijs] [.economischeZaken] (.bij .onderwijsCultuurWetenschap)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingGroenOnderwijs2017"
  vindplaats := "Stcrt. 2017, 62726"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2017-62726.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2017, 10, 26⟩
  bekendgemaakt := ⟨2017, 11, 3⟩
  ingang := .terugTot ⟨2017, 10, 26⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingGroenOnderwijs2017
