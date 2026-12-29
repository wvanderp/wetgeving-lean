import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling met betrekking tot visa lang verblijf

Bron: Stcrt. 2013, 16492. <https://zoek.officielebekendmakingen.nl/stcrt-2013-16492.html>
-/

namespace Bekendmakingen.HerindelingVisa2013

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "de verlening van visa met het oog op de toegang voor een verblijf met een duur van meer dan drie maanden". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.langdurigeVisa] [.buitenlandseZaken] (.bij .veiligheidJustitie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingVisa2013"
  vindplaats := "Stcrt. 2013, 16492"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2013-16492.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2013, 6, 10⟩
  bekendgemaakt := ⟨2013, 6, 20⟩
  ingang := .terugTot ⟨2013, 6, 1⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingVisa2013
