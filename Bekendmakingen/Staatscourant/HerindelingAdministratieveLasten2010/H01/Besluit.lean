import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling coördinatie van vermindering administratieve lasten voor het bedrijfsleven

Bron: Stcrt. 2010, 16529. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16529.html>
-/

namespace Bekendmakingen.HerindelingAdministratieveLasten2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "de coördinatie van de vermindering van administratieve lasten voor het bedrijfsleven". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.administratieveLasten] [.financien] (.bij .economischeZakenLandbouwInnovatie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingAdministratieveLasten2010"
  vindplaats := "Stcrt. 2010, 16529"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16529.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingAdministratieveLasten2010
