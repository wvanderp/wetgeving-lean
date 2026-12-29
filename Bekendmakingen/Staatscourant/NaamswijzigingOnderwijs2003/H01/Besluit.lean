import Basis.Ministerie
import Basis.Verwijzing

/-!
# Naamswijziging ministerie van OCW

Bron: Stcrt. 2003, 189. <https://zoek.officielebekendmakingen.nl/stcrt-2003-189-p14-SC61357.html>
-/

namespace Bekendmakingen.NaamswijzigingOnderwijs2003

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "De naam van het ministerie van Onderwijs, Cultuur en Wetenschappen wordt gewijzigd in: ministerie van Onderwijs, Cultuur en Wetenschap". -/
@[artikel "1"]
def art1_naam : List Verandering :=
  [.naamswijziging .onderwijsCultuurWetenschappen .onderwijsCultuurWetenschap]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingOnderwijs2003"
  vindplaats := "Stcrt. 2003, 189"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2003-189-p14-SC61357.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2003, 9, 30⟩
  bekendgemaakt := ⟨2003, 10, 1⟩
  ingang := .op ⟨2003, 10, 1⟩
  veranderingen := art1_naam

end Bekendmakingen.NaamswijzigingOnderwijs2003
