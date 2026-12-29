import Basis.Ministerie
import Basis.Verwijzing

/-!
# Naamswijziging ministerie LNV

Bron: Stcrt. 2003, 119. <https://zoek.officielebekendmakingen.nl/stcrt-2003-119-p18-SC40483.html>
-/

namespace Bekendmakingen.NaamswijzigingLandbouw2003

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "De naam van het ministerie van Landbouw, Natuurbeheer en Visserij wordt gewijzigd in: ministerie van Landbouw, Natuur en Voedselkwaliteit". -/
@[artikel "1"]
def art1_naam : List Verandering :=
  [.naamswijziging .landbouwNatuurbeheerVisserij .landbouwNatuurVoedselkwaliteit]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingLandbouw2003"
  vindplaats := "Stcrt. 2003, 119"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2003-119-p18-SC40483.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2003, 6, 24⟩
  bekendgemaakt := ⟨2003, 6, 25⟩
  ingang := .op ⟨2003, 7, 1⟩
  veranderingen := art1_naam

end Bekendmakingen.NaamswijzigingLandbouw2003
