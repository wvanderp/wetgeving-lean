import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overbrenging enige instellingen naar Onderwijs en Wetenschappen

Bron: Stb. 1967, 90. <https://wetten.overheid.nl/BWBR0002549/1967-03-15>
-/

namespace Bekendmakingen.OvergangKoninklijkeBibliotheek1967

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "gaat met ingang van 1 januari 1967 over naar het Departement van Onderwijs en Wetenschappen". -/
@[artikel "Enig"]
def enig_overgang : List Verandering :=
  [.taken [.koninklijkeBibliotheek] [.cultuurRecreatieMaatschappelijkWerk] (.bij .onderwijsWetenschappen)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangKoninklijkeBibliotheek1967"
  vindplaats := "Stb. 1967, 90"
  url := "https://wetten.overheid.nl/BWBR0002549/1967-03-15"
  grondslag := .grondwet 86
  ondertekend := ⟨1967, 1, 12⟩
  bekendgemaakt := ⟨1967, 2, 23⟩
  ingang := .op ⟨1967, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangKoninklijkeBibliotheek1967
