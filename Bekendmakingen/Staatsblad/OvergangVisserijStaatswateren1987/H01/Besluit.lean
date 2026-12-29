import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overdracht departementale taak beheer staatswateren

Bron: Stb. 1987, 319. <https://zoek.officielebekendmakingen.nl/stb-1987-319.html>
-/

namespace Bekendmakingen.OvergangVisserijStaatswateren1987

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "belast met de beheerstaak over de visserij in de staatswateren". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.visserijStaatswateren] [.financien] (.bij .landbouwVisserij)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangVisserijStaatswateren1987"
  vindplaats := "Stb. 1987, 319"
  url := "https://zoek.officielebekendmakingen.nl/stb-1987-319.html"
  grondslag := .grondwet 44
  ondertekend := ⟨1987, 5, 25⟩
  bekendgemaakt := ⟨1987, 7, 7⟩
  ingang := .op ⟨1987, 7, 8⟩
  veranderingen := art1_overgang

end Bekendmakingen.OvergangVisserijStaatswateren1987
