import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling integratie, inburgering en coördinatie integratie minderheden

Bron: Stcrt. 2007, 41. <https://zoek.officielebekendmakingen.nl/stcrt-2007-41-p8-SC79501.html>
-/

namespace Bekendmakingen.HerindelingIntegratie2007

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op de terreinen van integratie, inburgering en coördinatie integratie minderheden voor zover deze tot 22 februari 2007 was opgedragen aan Onze Minister van Justitie". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.integratie, .inburgering, .coordinatieMinderheden] [.justitie] (.bij .volkshuisvestingRuimtelijkeOrdeningMilieubeheer)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingIntegratie2007"
  vindplaats := "Stcrt. 2007, 41"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2007-41-p8-SC79501.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2007, 2, 22⟩
  bekendgemaakt := ⟨2007, 2, 27⟩
  ingang := .op ⟨2007, 2, 22⟩
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingIntegratie2007
