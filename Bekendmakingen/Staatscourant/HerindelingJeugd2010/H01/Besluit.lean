import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling inzake jeugd en gezin

Bron: Stcrt. 2010, 16540. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16540.html>
-/

namespace Bekendmakingen.HerindelingJeugd2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "behoudens de gesloten jeugdzorg voor jongeren buiten het strafrechtelijk kader". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.justitieleJeugdzorg] [.volksgezondheidWelzijnSport] (.bij .veiligheidJustitie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingJeugd2010"
  vindplaats := "Stcrt. 2010, 16540"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16540.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingJeugd2010
