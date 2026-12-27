import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling met betrekking tot dierproeven

Bron: Stcrt. 2013, 1026. <https://zoek.officielebekendmakingen.nl/stcrt-2013-1026.html>
-/

namespace Bekendmakingen.HerindelingDierproeven2013

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van dierproeven". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.dierproeven] [.volksgezondheidWelzijnSport] (.bij .economischeZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingDierproeven2013"
  vindplaats := "Stcrt. 2013, 1026"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2013-1026.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2013, 1, 7⟩
  bekendgemaakt := ⟨2013, 1, 18⟩
  ingang := .terugTot ⟨2013, 1, 1⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingDierproeven2013
