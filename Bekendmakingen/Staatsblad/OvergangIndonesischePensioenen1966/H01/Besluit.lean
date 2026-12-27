import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overbrenging Indonesische pensioenen naar Binnenlandse Zaken

Bron: Stb. 1966, 454. <https://wetten.overheid.nl/BWBR0002542/1967-01-01>
-/

namespace Bekendmakingen.OvergangIndonesischePensioenen1966

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De zorg voor de aangelegenheden betreffende de Indonesische pensioenen". -/
@[artikel "Enig artikel"]
def enig_overgang : List Verandering :=
  [.taken [.indonesischePensioenen] [.buitenlandseZaken] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangIndonesischePensioenen1966"
  vindplaats := "Stb. 1966, 454"
  url := "https://wetten.overheid.nl/BWBR0002542/1967-01-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1966, 10, 14⟩
  bekendgemaakt := ⟨1966, 11, 10⟩
  ingang := .op ⟨1967, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangIndonesischePensioenen1966
