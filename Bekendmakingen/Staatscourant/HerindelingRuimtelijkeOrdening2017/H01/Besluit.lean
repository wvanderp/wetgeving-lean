import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling ruimtelijke ontwikkeling, ruimtelijke ordening, Omgevingswet en Kadaster

Bron: Stcrt. 2017, 62725. <https://zoek.officielebekendmakingen.nl/stcrt-2017-62725.html>
-/

namespace Bekendmakingen.HerindelingRuimtelijkeOrdening2017

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van de ruimtelijke ontwikkeling, ruimtelijke ordening". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.ruimtelijkeOrdening, .kadaster] [.infrastructuurMilieu] (.bij .binnenlandseZakenKoninkrijksrelaties)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingRuimtelijkeOrdening2017"
  vindplaats := "Stcrt. 2017, 62725"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2017-62725.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2017, 10, 26⟩
  bekendgemaakt := ⟨2017, 11, 3⟩
  ingang := .terugTot ⟨2017, 10, 26⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingRuimtelijkeOrdening2017
