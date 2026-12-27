import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overbrenging woonschepen naar Volkshuisvesting en Ruimtelijke Ordening

Bron: Stb. 1970, 651. <https://wetten.overheid.nl/BWBR0002736/1971-01-01>
-/

namespace Bekendmakingen.OvergangWoonschepen1970

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De zorg voor de aangelegenheden betreffende woonschepen". -/
@[artikel "Enig"]
def enig_overgang : List Verandering :=
  [.taken [.woonschepen] [.cultuurRecreatieMaatschappelijkWerk] (.bij .volkshuisvestingRuimtelijkeOrdening)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangWoonschepen1970"
  vindplaats := "Stb. 1970, 651"
  url := "https://wetten.overheid.nl/BWBR0002736/1971-01-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1970, 12, 10⟩
  bekendgemaakt := ⟨1971, 1, 19⟩
  ingang := .op ⟨1971, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangWoonschepen1970
