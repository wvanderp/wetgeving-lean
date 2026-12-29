import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging ministerie van Veiligheid en Justitie

Bron: Stcrt. 2017, 62719. <https://zoek.officielebekendmakingen.nl/stcrt-2017-62719.html>
-/

namespace Bekendmakingen.NaamswijzigingJustitie2017

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De naam van het ministerie van Veiligheid en Justitie te wijzigen in: ministerie van Justitie en Veiligheid". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .veiligheidJustitie .justitieVeiligheid]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingJustitie2017"
  vindplaats := "Stcrt. 2017, 62719"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2017-62719.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2017, 10, 26⟩
  bekendgemaakt := ⟨2017, 11, 3⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingJustitie2017
