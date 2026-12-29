import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling vreemdelingenzaken (2012)

Bron: Stcrt. 2012, 23043. <https://zoek.officielebekendmakingen.nl/stcrt-2012-23043.html>
-/

namespace Bekendmakingen.HerindelingVreemdelingenzaken2012

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van vreemdelingenzaken, met inbegrip van de Immigratie- en Naturalisatiedienst". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.vreemdelingenzaken, .nederlanderschap] [.binnenlandseZakenKoninkrijksrelaties] (.bij .veiligheidJustitie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingVreemdelingenzaken2012"
  vindplaats := "Stcrt. 2012, 23043"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2012-23043.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2012, 11, 5⟩
  bekendgemaakt := ⟨2012, 11, 8⟩
  ingang := .terugTot ⟨2012, 11, 5⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingVreemdelingenzaken2012
