import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Ministerie van Economische Zaken en Klimaat

Bron: Stcrt. 2024, 22493. <https://zoek.officielebekendmakingen.nl/stcrt-2024-22493.html>
-/

namespace Bekendmakingen.NaamswijzigingEconomie2024

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De naam van het Ministerie van Economische Zaken en Klimaat te wijzigen in: het Ministerie van Economische Zaken". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .economischeZakenKlimaat .economischeZaken]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingEconomie2024"
  vindplaats := "Stcrt. 2024, 22493"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2024-22493.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2024, 7, 2⟩
  bekendgemaakt := ⟨2024, 7, 4⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingEconomie2024
