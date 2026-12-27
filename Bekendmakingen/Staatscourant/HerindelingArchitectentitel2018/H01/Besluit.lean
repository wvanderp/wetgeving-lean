import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling taken Wet op de architectentitel

Bron: Stcrt. 2018, 15985. <https://zoek.officielebekendmakingen.nl/stcrt-2018-15985.html>
-/

namespace Bekendmakingen.HerindelingArchitectentitel2018

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "de zorg voor de Wet op de architectentitel". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.architectentitel] [.binnenlandseZakenKoninkrijksrelaties] (.bij .onderwijsCultuurWetenschap)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingArchitectentitel2018"
  vindplaats := "Stcrt. 2018, 15985"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2018-15985.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2018, 3, 9⟩
  bekendgemaakt := ⟨2018, 3, 22⟩
  ingang := .op ⟨2018, 3, 22⟩
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingArchitectentitel2018
