import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit taak Departement van Verkeer en Waterstaat voor buskruit

Bron: Stb. 1955, 529. <https://wetten.overheid.nl/BWBR0002199/1956-01-01>
-/

namespace Bekendmakingen.OvergangBuskruit1955

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "overgedragen aan het Hoofd van het Departement van Verkeer en Waterstaat". -/
@[artikel "Enig artikel"]
def enig_overgang : List Verandering :=
  [.taken [.buskruit] [.binnenlandseZaken] (.bij .verkeerWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangBuskruit1955"
  vindplaats := "Stb. 1955, 529"
  url := "https://wetten.overheid.nl/BWBR0002199/1956-01-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1955, 11, 25⟩
  bekendgemaakt := ⟨1955, 12, 6⟩
  ingang := .op ⟨1956, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangBuskruit1955
