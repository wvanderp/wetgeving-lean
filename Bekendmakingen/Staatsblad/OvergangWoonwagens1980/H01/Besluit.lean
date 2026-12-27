import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overbrenging zorg huisvesting woonwagenbevolking naar Volkshuisvesting en Ruimtelijke Ordening

Bron: Stb. 1980, 463. <https://wetten.overheid.nl/BWBR0003335/1980-09-24>
-/

namespace Bekendmakingen.OvergangWoonwagens1980

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De zorg voor de huisvesting van de woonwagenbevolking ter zake van woonwagens en standplaatsen". -/
@[artikel "Enig"]
def enig_overgang : List Verandering :=
  [.taken [.woonwagens] [.cultuurRecreatieMaatschappelijkWerk] (.bij .volkshuisvestingRuimtelijkeOrdening)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangWoonwagens1980"
  vindplaats := "Stb. 1980, 463"
  url := "https://wetten.overheid.nl/BWBR0003335/1980-09-24"
  grondslag := .grondwet 86
  ondertekend := ⟨1980, 8, 21⟩
  bekendgemaakt := ⟨1980, 9, 4⟩
  ingang := .op ⟨1980, 9, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangWoonwagens1980
