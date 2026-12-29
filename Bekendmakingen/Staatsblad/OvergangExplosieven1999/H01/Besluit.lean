import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling van departementale taken 1999

Bron: Stb. 1999, 304. <https://wetten.overheid.nl/BWBR0010580/2000-01-01>
-/

namespace Bekendmakingen.OvergangExplosieven1999

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "voorzover deze taak tot 1 januari 2000 was opgedragen aan Onze Minister van Financiën". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.explosieven] [.financien] (.bij .binnenlandseZakenKoninkrijksrelaties)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangExplosieven1999"
  vindplaats := "Stb. 1999, 304"
  url := "https://wetten.overheid.nl/BWBR0010580/2000-01-01"
  grondslag := .grondwet 44
  ondertekend := ⟨1999, 7, 2⟩
  bekendgemaakt := ⟨1999, 7, 20⟩
  ingang := .op ⟨2000, 1, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.OvergangExplosieven1999
