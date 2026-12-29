import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging ministerie van Economische Zaken, Landbouw en Innovatie

Bron: Stcrt. 2012, 23040. <https://zoek.officielebekendmakingen.nl/stcrt-2012-23040.html>
-/

namespace Bekendmakingen.NaamswijzigingEconomie2012

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De naam van het ministerie van Economische Zaken, Landbouw en Innovatie te wijzigen in: ministerie van Economische Zaken". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .economischeZakenLandbouwInnovatie .economischeZaken]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingEconomie2012"
  vindplaats := "Stcrt. 2012, 23040"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2012-23040.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2012, 11, 5⟩
  bekendgemaakt := ⟨2012, 11, 8⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingEconomie2012
