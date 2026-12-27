import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging ministerie van Infrastructuur en Milieu

Bron: Stcrt. 2017, 62720. <https://zoek.officielebekendmakingen.nl/stcrt-2017-62720.html>
-/

namespace Bekendmakingen.NaamswijzigingInfrastructuur2017

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De naam van het ministerie van Infrastructuur en Milieu te wijzigen in: ministerie van Infrastructuur en Waterstaat". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .infrastructuurMilieu .infrastructuurWaterstaat]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingInfrastructuur2017"
  vindplaats := "Stcrt. 2017, 62720"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2017-62720.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2017, 10, 26⟩
  bekendgemaakt := ⟨2017, 11, 3⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingInfrastructuur2017
