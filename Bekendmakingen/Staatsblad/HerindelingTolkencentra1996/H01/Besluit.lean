import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak tolkencentra

Bron: Stb. 1996, 224. <https://zoek.officielebekendmakingen.nl/stb-1996-224.html>
-/

namespace Bekendmakingen.HerindelingTolkencentra1996

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "op het terrein van de tolkencentra". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.tolkencentra] [.volksgezondheidWelzijnSport] (.bij .justitie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingTolkencentra1996"
  vindplaats := "Stb. 1996, 224"
  url := "https://zoek.officielebekendmakingen.nl/stb-1996-224.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1996, 4, 3⟩
  bekendgemaakt := ⟨1996, 4, 23⟩
  ingang := .terugTot ⟨1996, 1, 1⟩ 0
  veranderingen := enig_overgang

end Bekendmakingen.HerindelingTolkencentra1996
