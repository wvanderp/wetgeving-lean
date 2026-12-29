import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling rijksvastgoed

Bron: Stcrt. 2012, 23045. <https://zoek.officielebekendmakingen.nl/stcrt-2012-23045.html>
-/

namespace Bekendmakingen.HerindelingRijksvastgoed2012

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van rijksvastgoed, met inbegrip van het Rijksvastgoed- en Ontwikkelingsbedrijf". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.rijksvastgoed] [.financien] (.bij .binnenlandseZakenKoninkrijksrelaties)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingRijksvastgoed2012"
  vindplaats := "Stcrt. 2012, 23045"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2012-23045.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2012, 11, 5⟩
  bekendgemaakt := ⟨2012, 11, 8⟩
  ingang := .terugTot ⟨2012, 11, 5⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingRijksvastgoed2012
