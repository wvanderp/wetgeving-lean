import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging ministerie van Economische Zaken

Bron: Stcrt. 2017, 62722. <https://zoek.officielebekendmakingen.nl/stcrt-2017-62722.html>
-/

namespace Bekendmakingen.NaamswijzigingEconomie2017

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De naam van het ministerie van Economische Zaken te wijzigen in: ministerie van Economische Zaken en Klimaat". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .economischeZaken .economischeZakenKlimaat]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingEconomie2017"
  vindplaats := "Stcrt. 2017, 62722"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2017-62722.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2017, 10, 26⟩
  bekendgemaakt := ⟨2017, 11, 3⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingEconomie2017
