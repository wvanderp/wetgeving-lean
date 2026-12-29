import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling m.b.t. elektrisch vervoer

Bron: Stcrt. 2018, 9999. <https://zoek.officielebekendmakingen.nl/stcrt-2018-9999.html>
-/

namespace Bekendmakingen.HerindelingElektrischVervoer2018

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van elektrisch vervoer voortvloeiend uit de Europese en nationale regels voor elektrisch vervoer". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.elektrischVervoer] [.economischeZaken] (.bij .infrastructuurWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingElektrischVervoer2018"
  vindplaats := "Stcrt. 2018, 9999"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2018-9999.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2018, 2, 14⟩
  bekendgemaakt := ⟨2018, 2, 23⟩
  ingang := .terugTot ⟨2017, 10, 26⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingElektrischVervoer2018
