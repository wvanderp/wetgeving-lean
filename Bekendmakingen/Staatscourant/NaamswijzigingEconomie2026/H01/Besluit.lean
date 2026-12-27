import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Ministerie van Economische Zaken

Bron: Stcrt. 2026, 8176. <https://zoek.officielebekendmakingen.nl/stcrt-2026-8176.html>
-/

namespace Bekendmakingen.NaamswijzigingEconomie2026

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De naam van het Ministerie van Economische Zaken te wijzigen in: Ministerie van Economische Zaken en Klimaat". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .economischeZaken .economischeZakenKlimaat]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingEconomie2026"
  vindplaats := "Stcrt. 2026, 8176"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2026-8176.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2026, 2, 23⟩
  bekendgemaakt := ⟨2026, 2, 24⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingEconomie2026
