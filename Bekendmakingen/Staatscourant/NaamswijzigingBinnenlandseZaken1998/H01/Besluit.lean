import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit houdende naamswijziging van het Ministerie van Binnenlandse Zaken

Bron: Stcrt. 1998, 145. <https://wetten.overheid.nl/BWBR0009829/1998-08-06>
-/

namespace Bekendmakingen.NaamswijzigingBinnenlandseZaken1998

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "te wijzigen in: ministerie van Binnenlandse Zaken en Koninkrijksrelaties". -/
@[artikel "Enig artikel"]
def enig_naam : List Verandering :=
  [.naamswijziging .binnenlandseZaken .binnenlandseZakenKoninkrijksrelaties]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingBinnenlandseZaken1998"
  vindplaats := "Stcrt. 1998, 145"
  url := "https://wetten.overheid.nl/BWBR0009829/1998-08-06"
  grondslag := .grondwet 44
  ondertekend := ⟨1998, 8, 3⟩
  bekendgemaakt := ⟨1998, 8, 4⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingBinnenlandseZaken1998
