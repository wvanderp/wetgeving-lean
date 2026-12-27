import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Departement van Sociale Zaken

Bron: Stb. 1951, 396. <https://zoek.officielebekendmakingen.nl/stb-1951-396.html>
-/

namespace Bekendmakingen.NaamswijzigingSocialeZaken1951

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "de naam van het Departement van Sociale Zaken te wijzigen in die. van: Departement van Sociale Zaken en Volksgezondheid". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .socialeZaken .socialeZakenVolksgezondheid]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingSocialeZaken1951"
  vindplaats := "Stb. 1951, 396"
  url := "https://zoek.officielebekendmakingen.nl/stb-1951-396.html"
  grondslag := .grondwet 79
  ondertekend := ⟨1951, 8, 20⟩
  bekendgemaakt := ⟨1951, 9, 11⟩
  ingang := .op ⟨1951, 9, 15⟩
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingSocialeZaken1951
