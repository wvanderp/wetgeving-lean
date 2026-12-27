import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overbrenging doelmatige organisatie rijksdienst naar Binnenlandse Zaken

Bron: Stb. 1965, 350. <https://wetten.overheid.nl/BWBR0002498/1965-09-01>
-/

namespace Bekendmakingen.OvergangOrganisatieRijksdienst1965

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De aangelegenheden betreffende de doelmatige organisatie in de rijksdienst". -/
@[artikel "Enig"]
def enig_overgang : List Verandering :=
  [.taken [.organisatieRijksdienst] [.financien] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangOrganisatieRijksdienst1965"
  vindplaats := "Stb. 1965, 350"
  url := "https://wetten.overheid.nl/BWBR0002498/1965-09-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1965, 7, 22⟩
  bekendgemaakt := ⟨1965, 8, 26⟩
  ingang := .op ⟨1965, 9, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangOrganisatieRijksdienst1965
