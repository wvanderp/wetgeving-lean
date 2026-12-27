import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling kindregelingen

Bron: Stcrt. 2010, 16542. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16542.html>
-/

namespace Bekendmakingen.HerindelingKindregelingen2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van het kindgebonden budget, de kinderbijslag en de tegemoetkoming ouders thuiswonende gehandicapte kinderen". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.kindregelingen] [.volksgezondheidWelzijnSport] (.bij .socialeZakenWerkgelegenheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingKindregelingen2010"
  vindplaats := "Stcrt. 2010, 16542"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16542.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingKindregelingen2010
