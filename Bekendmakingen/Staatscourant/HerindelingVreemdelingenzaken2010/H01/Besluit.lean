import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling vreemdelingenzaken (2010)

Bron: Stcrt. 2010, 16527. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16527.html>
-/

namespace Bekendmakingen.HerindelingVreemdelingenzaken2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van vreemdelingenzaken, met inbegrip van de Immigratie- en Naturalisatiedienst". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.vreemdelingenzaken, .nederlanderschap] [.justitie] (.bij .binnenlandseZakenKoninkrijksrelaties)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingVreemdelingenzaken2010"
  vindplaats := "Stcrt. 2010, 16527"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16527.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingVreemdelingenzaken2010
