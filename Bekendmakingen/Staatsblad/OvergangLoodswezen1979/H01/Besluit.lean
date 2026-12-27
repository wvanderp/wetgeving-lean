import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overgang Directoraat-Generaal van het Rijksloodswezen naar Verkeer en Waterstaat

Bron: Stb. 1979, 702. <https://wetten.overheid.nl/BWBR0003282/1980-01-01>
-/

namespace Bekendmakingen.OvergangLoodswezen1979

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Het Directoraat-Generaal van het Rijksloodswezen gaat van het departement van Defensie over naar het departement van Verkeer en Waterstaat". -/
@[artikel "I"]
def enig_overgang : List Verandering :=
  [.taken [.loodswezen] [.defensie] (.bij .verkeerWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangLoodswezen1979"
  vindplaats := "Stb. 1979, 702"
  url := "https://wetten.overheid.nl/BWBR0003282/1980-01-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1979, 12, 12⟩
  bekendgemaakt := ⟨1979, 12, 27⟩
  ingang := .op ⟨1980, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangLoodswezen1979
