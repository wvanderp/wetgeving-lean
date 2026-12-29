import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling versterking gebouwen en toekomstbestendig maken Groningen

Bron: Stcrt. 2019, 61402. <https://zoek.officielebekendmakingen.nl/stcrt-2019-61402-n1.html>
-/

namespace Bekendmakingen.HerindelingGroningen2019

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "de zorg voor het versterken van gebouwen in Groningen". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.versterkingGroningen] [.economischeZakenKlimaat] (.bij .binnenlandseZakenKoninkrijksrelaties)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingGroningen2019"
  vindplaats := "Stcrt. 2019, 61402"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2019-61402-n1.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2019, 10, 31⟩
  bekendgemaakt := ⟨2019, 12, 6⟩
  ingang := .terugTot ⟨2019, 10, 16⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingGroningen2019
