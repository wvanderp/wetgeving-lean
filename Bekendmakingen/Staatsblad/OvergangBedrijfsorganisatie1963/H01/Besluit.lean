import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit wijziging taakverdeling departementen 1963

Bron: Stb. 1963, 357. <https://wetten.overheid.nl/BWBR0002423/1963-07-24>
-/

namespace Bekendmakingen.OvergangBedrijfsorganisatie1963

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "onder te brengen bij het Departement van Sociale Zaken en Volksgezondheid". -/
@[artikel "onbenoemd"]
def enig_overgang : List Verandering :=
  [.taken [.bezitsvorming, .bedrijfsorganisatie] [.algemeneZaken] (.bij .socialeZakenVolksgezondheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangBedrijfsorganisatie1963"
  vindplaats := "Stb. 1963, 357"
  url := "https://wetten.overheid.nl/BWBR0002423/1963-07-24"
  grondslag := .grondwet 86
  ondertekend := ⟨1963, 8, 1⟩
  bekendgemaakt := ⟨1963, 8, 16⟩
  ingang := .op ⟨1963, 7, 24⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangBedrijfsorganisatie1963
