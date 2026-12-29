import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit coördinatie civiele verdediging en taakverdeling departementen

Bron: Stb. 1971, 643. <https://wetten.overheid.nl/BWBR0002789/1971-11-01>
-/

namespace Bekendmakingen.OvergangCivieleVerdediging1971

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "voor de coördinatie van het beleid met betrekking tot de civiele verdediging gaat over op Onze Minister van Binnenlandse Zaken". -/
@[artikel "I"]
def enig_overgang : List Verandering :=
  [.taken [.civieleVerdediging] [.algemeneZaken] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangCivieleVerdediging1971"
  vindplaats := "Stb. 1971, 643"
  url := "https://wetten.overheid.nl/BWBR0002789/1971-11-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1971, 11, 1⟩
  bekendgemaakt := ⟨1971, 11, 11⟩
  ingang := .op ⟨1971, 11, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangCivieleVerdediging1971
