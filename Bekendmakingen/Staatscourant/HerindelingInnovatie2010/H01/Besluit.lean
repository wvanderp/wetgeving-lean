import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling innovatie

Bron: Stcrt. 2010, 16530. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16530.html>
-/

namespace Bekendmakingen.HerindelingInnovatie2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van innovatie, voor zover deze voor 14 oktober 2010 was opgedragen aan Onze Minister van Onderwijs, Cultuur en Wetenschap en Onze Minister van Verkeer en Waterstaat". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.innovatie] [.onderwijsCultuurWetenschap, .verkeerWaterstaat] (.bij .economischeZakenLandbouwInnovatie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingInnovatie2010"
  vindplaats := "Stcrt. 2010, 16530"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16530.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingInnovatie2010
