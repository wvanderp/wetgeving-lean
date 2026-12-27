import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overgang kernfysische dienst naar Volkshuisvesting, Ruimtelijke Ordening en Milieubeheer

Bron: Stb. 2000, 244. <https://wetten.overheid.nl/BWBR0011379/2003-11-21>
-/

namespace Bekendmakingen.OvergangKernfysischeDienst2000

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "De Kernfysische Dienst van het ministerie van Sociale Zaken en Werkgelegenheid wordt overgeplaatst naar het ministerie van Volkshuisvesting, Ruimtelijke Ordening en Milieubeheer". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.kernfysischeDienst] [.socialeZakenWerkgelegenheid] (.bij .volkshuisvestingRuimtelijkeOrdeningMilieubeheer)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangKernfysischeDienst2000"
  vindplaats := "Stb. 2000, 244"
  url := "https://wetten.overheid.nl/BWBR0011379/2003-11-21"
  grondslag := .grondwet 44
  ondertekend := ⟨2000, 5, 24⟩
  bekendgemaakt := ⟨2000, 6, 20⟩
  ingang := .op ⟨2000, 6, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.OvergangKernfysischeDienst2000
