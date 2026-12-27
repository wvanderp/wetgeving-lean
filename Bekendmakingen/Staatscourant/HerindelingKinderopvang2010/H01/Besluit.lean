import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling kinderopvang

Bron: Stcrt. 2010, 16541. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16541.html>
-/

namespace Bekendmakingen.HerindelingKinderopvang2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van kinderopvang, voor zover deze voor 14 oktober 2010 was opgedragen aan Onze Minister van Onderwijs, Cultuur en Wetenschap". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.kinderopvang] [.onderwijsCultuurWetenschap] (.bij .socialeZakenWerkgelegenheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingKinderopvang2010"
  vindplaats := "Stcrt. 2010, 16541"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16541.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingKinderopvang2010
