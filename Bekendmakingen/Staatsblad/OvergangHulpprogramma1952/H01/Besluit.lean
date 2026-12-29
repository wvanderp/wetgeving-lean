import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit wijziging taak Departementen van Economische Zaken en Buitenlandse Zaken

Bron: Stb. 1952, 500. <https://wetten.overheid.nl/BWBR0002100/1952-11-01>
-/

namespace Bekendmakingen.OvergangHulpprogramma1952

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De werkzaamheden van het Regeringscommissariaat voor het Economische en Militaire Hulpprogramma". -/
@[artikel "Enig"]
def enig_overgang : List Verandering :=
  [.taken [.economischMilitairHulpprogramma] [.economischeZaken] (.bij .buitenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangHulpprogramma1952"
  vindplaats := "Stb. 1952, 500"
  url := "https://wetten.overheid.nl/BWBR0002100/1952-11-01"
  grondslag := .grondwet 79
  ondertekend := ⟨1952, 10, 14⟩
  bekendgemaakt := ⟨1952, 10, 28⟩
  ingang := .op ⟨1952, 11, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangHulpprogramma1952
