import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling departement van Volksgezondheid en Milieuhygiëne

Bron: Stb. 1971, 451. <https://wetten.overheid.nl/BWBR0002774/1971-08-18>
-/

namespace Bekendmakingen.InstellingVolksgezondheid1971

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "in te stellen een departement van Volksgezondheid en Milieuhygiëne". -/
@[artikel "Enig artikel"]
def enig_instelling : List Verandering :=
  [.instelling .volksgezondheidMilieuhygiene,
   .taken [.volksgezondheid, .milieuhygiene] [.socialeZakenVolksgezondheid] (.bij .volksgezondheidMilieuhygiene)]

/-- Het besluit: "de naam van het departement van Sociale Zaken en Volksgezondheid te wijzigen in: departement van Sociale Zaken". -/
@[artikel "Enig artikel"]
def enig_naam : List Verandering :=
  [.naamswijziging .socialeZakenVolksgezondheid .socialeZaken]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingVolksgezondheid1971"
  vindplaats := "Stb. 1971, 451"
  url := "https://wetten.overheid.nl/BWBR0002774/1971-08-18"
  grondslag := .grondwet 86
  ondertekend := ⟨1971, 7, 6⟩
  bekendgemaakt := ⟨1971, 7, 29⟩
  ingang := .nietBepaald
  veranderingen := enig_instelling ++ enig_naam

end Bekendmakingen.InstellingVolksgezondheid1971
