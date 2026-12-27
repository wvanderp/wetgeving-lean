import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging ministerie van Justitie

Bron: Stcrt. 2010, 16523. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16523.html>
-/

namespace Bekendmakingen.NaamswijzigingJustitie2010

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De naam van het ministerie van Justitie te wijzigen in: ministerie van Veiligheid en Justitie". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .justitie .veiligheidJustitie]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingJustitie2010"
  vindplaats := "Stcrt. 2010, 16523"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16523.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingJustitie2010
