import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling departementale taken met betrekking tot het wetenschapsbeleid en het technologiebeleid

Bron: Stb. 1984, 335. <https://wetten.overheid.nl/BWBR0003690/1983-09-06>
-/

namespace Bekendmakingen.HerindelingTechnologiebeleid1984

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "Onze Minister van Economische Zaken wordt belast met de zorg voor het innovatie- en technologiebeleid". -/
@[artikel "1"]
def art1_technologie : List Verandering :=
  [.taken [.technologiebeleid] [] (.bij .economischeZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingTechnologiebeleid1984"
  vindplaats := "Stb. 1984, 335"
  url := "https://wetten.overheid.nl/BWBR0003690/1983-09-06"
  grondslag := .grondwet 44
  ondertekend := ⟨1984, 7, 4⟩
  bekendgemaakt := ⟨1984, 7, 24⟩
  ingang := .terugTot ⟨1983, 9, 6⟩ 0
  veranderingen := art1_technologie

end Bekendmakingen.HerindelingTechnologiebeleid1984
