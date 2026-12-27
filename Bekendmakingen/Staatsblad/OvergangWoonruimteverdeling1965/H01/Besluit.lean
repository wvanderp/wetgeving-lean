import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit wijziging taak Cultuur, Recreatie en Maatschappelijk Werk en Volkshuisvesting en Ruimtelijke Ordening

Bron: Stb. 1965, 291. <https://wetten.overheid.nl/BWBR0002492/1965-06-15>
-/

namespace Bekendmakingen.OvergangWoonruimteverdeling1965

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De zorg voor de bevordering van de doelmatige verdeling van de woongelegenheid over de bevolking". -/
@[artikel "Enig"]
def enig_overgang : List Verandering :=
  [.taken [.woonruimteverdeling] [.cultuurRecreatieMaatschappelijkWerk] (.bij .volkshuisvestingRuimtelijkeOrdening)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangWoonruimteverdeling1965"
  vindplaats := "Stb. 1965, 291"
  url := "https://wetten.overheid.nl/BWBR0002492/1965-06-15"
  grondslag := .grondwet 86
  ondertekend := ⟨1965, 6, 15⟩
  bekendgemaakt := ⟨1965, 7, 15⟩
  ingang := .op ⟨1965, 6, 15⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangWoonruimteverdeling1965
