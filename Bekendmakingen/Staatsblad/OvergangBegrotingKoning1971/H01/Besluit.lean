import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit wijziging taakverdeling van departementen 1971

Bron: Stb. 1971, 526. <https://wetten.overheid.nl/BWBR0002780/1971-09-22>
-/

namespace Bekendmakingen.OvergangBegrotingKoning1971

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De aangelegenheden betreffende het beheer van Hoofdstuk I der Rijksbegroting onder te brengen bij het departement van Algemene Zaken". -/
@[artikel "onbenoemd"]
def enig_overgang : List Verandering :=
  [.taken [.begrotingHoofdstukI] [] (.bij .algemeneZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangBegrotingKoning1971"
  vindplaats := "Stb. 1971, 526"
  url := "https://wetten.overheid.nl/BWBR0002780/1971-09-22"
  grondslag := .grondwet 86
  ondertekend := ⟨1971, 8, 4⟩
  bekendgemaakt := ⟨1971, 9, 2⟩
  ingang := .nietBepaald
  veranderingen := enig_overgang

end Bekendmakingen.OvergangBegrotingKoning1971
