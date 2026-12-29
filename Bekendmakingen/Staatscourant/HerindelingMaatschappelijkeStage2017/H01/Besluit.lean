import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling m.b.t. maatschappelijke stage

Bron: Stcrt. 2017, 62728. <https://zoek.officielebekendmakingen.nl/stcrt-2017-62728.html>
-/

namespace Bekendmakingen.HerindelingMaatschappelijkeStage2017

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van de maatschappelijke stage". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.maatschappelijkeStage] [.onderwijsCultuurWetenschap] (.bij .volksgezondheidWelzijnSport)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingMaatschappelijkeStage2017"
  vindplaats := "Stcrt. 2017, 62728"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2017-62728.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2017, 10, 26⟩
  bekendgemaakt := ⟨2017, 11, 3⟩
  ingang := .terugTot ⟨2017, 10, 26⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingMaatschappelijkeStage2017
