import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling veiligheid

Bron: Stcrt. 2010, 16528. <https://zoek.officielebekendmakingen.nl/stcrt-2010-16528.html>
-/

namespace Bekendmakingen.HerindelingVeiligheid2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van veiligheid behoudens de Algemene Inlichtingen- en Veiligheidsdienst". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.veiligheid] [.binnenlandseZakenKoninkrijksrelaties] (.bij .veiligheidJustitie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingVeiligheid2010"
  vindplaats := "Stcrt. 2010, 16528"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-16528.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 10, 14⟩
  bekendgemaakt := ⟨2010, 10, 18⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingVeiligheid2010
