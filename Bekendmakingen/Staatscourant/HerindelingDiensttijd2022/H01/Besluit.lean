import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling maatschappelijke diensttijd

Bron: Stcrt. 2022, 1358. <https://zoek.officielebekendmakingen.nl/stcrt-2022-1358.html>
-/

namespace Bekendmakingen.HerindelingDiensttijd2022

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van maatschappelijke diensttijd". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.maatschappelijkeDiensttijd] [.volksgezondheidWelzijnSport] (.bij .onderwijsCultuurWetenschap)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingDiensttijd2022"
  vindplaats := "Stcrt. 2022, 1358"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2022-1358.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2022, 1, 10⟩
  bekendgemaakt := ⟨2022, 1, 17⟩
  ingang := .terugTot ⟨2022, 1, 10⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingDiensttijd2022
