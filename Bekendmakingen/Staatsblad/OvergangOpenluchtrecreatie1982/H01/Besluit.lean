import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling departementale taak met betrekking tot openluchtrecreatie

Bron: Stb. 1982, 628. <https://wetten.overheid.nl/BWBR0003535/1982-11-18>
-/

namespace Bekendmakingen.OvergangOpenluchtrecreatie1982

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "Onze Minister van Landbouw en Visserij te belasten met de zorg voor de openluchtrecreatie". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.openluchtrecreatie] [.welzijnVolksgezondheidCultuur] (.bij .landbouwVisserij)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangOpenluchtrecreatie1982"
  vindplaats := "Stb. 1982, 628"
  url := "https://wetten.overheid.nl/BWBR0003535/1982-11-18"
  grondslag := .grondwet 86
  ondertekend := ⟨1982, 11, 10⟩
  bekendgemaakt := ⟨1982, 11, 18⟩
  ingang := .op ⟨1982, 11, 10⟩
  veranderingen := art1_overgang

end Bekendmakingen.OvergangOpenluchtrecreatie1982
