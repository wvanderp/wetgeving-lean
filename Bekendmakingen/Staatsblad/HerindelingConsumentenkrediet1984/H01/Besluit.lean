import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak consumentenkrediet

Bron: Stb. 1984, 316. <https://zoek.officielebekendmakingen.nl/stb-1984-316.html>
-/

namespace Bekendmakingen.HerindelingConsumentenkrediet1984

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "te belasten met de zorg voor het consumentenkrediet". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.consumentenkrediet] [.welzijnVolksgezondheidCultuur] (.bij .economischeZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingConsumentenkrediet1984"
  vindplaats := "Stb. 1984, 316"
  url := "https://zoek.officielebekendmakingen.nl/stb-1984-316.html"
  grondslag := .nietGenoemd
  ondertekend := ⟨1984, 6, 27⟩
  bekendgemaakt := ⟨1984, 7, 17⟩
  ingang := .op ⟨1984, 6, 27⟩
  veranderingen := enig_overgang

end Bekendmakingen.HerindelingConsumentenkrediet1984
