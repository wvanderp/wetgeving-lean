import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling ministeriële taak Economische Controledienst

Bron: Stb. 1999, 339. <https://zoek.officielebekendmakingen.nl/stb-1999-339.html>
-/

namespace Bekendmakingen.HerindelingControledienst1999

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "belast met de zorg voor de Economische Controledienst". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.economischeControledienst] [.economischeZaken] (.bij .financien)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingControledienst1999"
  vindplaats := "Stb. 1999, 339"
  url := "https://zoek.officielebekendmakingen.nl/stb-1999-339.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1999, 7, 6⟩
  bekendgemaakt := ⟨1999, 8, 12⟩
  ingang := .op ⟨1999, 9, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingControledienst1999
