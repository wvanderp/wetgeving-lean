import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak particuliere residentiële jeugdhulpverlening

Bron: Stb. 1986, 671. <https://zoek.officielebekendmakingen.nl/stb-1986-671.html>
-/

namespace Bekendmakingen.HerindelingKinderbescherming1986

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "te belasten met de zorg voor de particuliere inrichtingen op het terrein van de kinderbescherming". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.kinderbeschermingsinrichtingen] [.justitie] (.bij .welzijnVolksgezondheidCultuur)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingKinderbescherming1986"
  vindplaats := "Stb. 1986, 671"
  url := "https://zoek.officielebekendmakingen.nl/stb-1986-671.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1986, 12, 23⟩
  bekendgemaakt := ⟨1986, 12, 30⟩
  ingang := .op ⟨1987, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.HerindelingKinderbescherming1986
