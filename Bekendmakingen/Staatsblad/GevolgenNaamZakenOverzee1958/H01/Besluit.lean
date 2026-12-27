import Basis.Ministerie
import Basis.Verwijzing

/-!
# Wet gevolgen naamswijziging Departement van Overzeese Rijksdelen

Bron: Stb. 1958, 67. <https://zoek.officielebekendmakingen.nl/stb-1958-67.html>
-/

namespace Bekendmakingen.GevolgenNaamZakenOverzee1958

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "14 februari 1957 af onder die benaming verstaan Onze". -/
@[artikel "I"]
def enig_naam : List Verandering :=
  [.naamswijziging .overzeeseRijksdelen .zakenOverzee]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "GevolgenNaamZakenOverzee1958"
  vindplaats := "Stb. 1958, 67"
  url := "https://zoek.officielebekendmakingen.nl/stb-1958-67.html"
  grondslag := .wet
  ondertekend := ⟨1958, 1, 23⟩
  bekendgemaakt := ⟨1958, 2, 14⟩
  ingang := .op ⟨1957, 2, 14⟩
  veranderingen := enig_naam

end Bekendmakingen.GevolgenNaamZakenOverzee1958
