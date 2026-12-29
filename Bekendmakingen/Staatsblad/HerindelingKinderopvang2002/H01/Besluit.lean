import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak kinderopvang

Bron: Stb. 2002, 417. <https://zoek.officielebekendmakingen.nl/stb-2002-417.html>
-/

namespace Bekendmakingen.HerindelingKinderopvang2002

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van kinderopvang". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.kinderopvang] [.volksgezondheidWelzijnSport] (.bij .socialeZakenWerkgelegenheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingKinderopvang2002"
  vindplaats := "Stb. 2002, 417"
  url := "https://zoek.officielebekendmakingen.nl/stb-2002-417.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2002, 7, 22⟩
  bekendgemaakt := ⟨2002, 8, 8⟩
  ingang := .terugTot ⟨2002, 7, 22⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingKinderopvang2002
