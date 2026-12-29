import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling Nucleaire veiligheid en stralingsbescherming

Bron: Stcrt. 2015, 11080. <https://zoek.officielebekendmakingen.nl/stcrt-2015-11080.html>
-/

namespace Bekendmakingen.HerindelingNucleaireVeiligheid2015

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van nucleaire veiligheid en stralingsbescherming". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.nucleaireVeiligheid, .kernenergiewet] [.economischeZaken] (.bij .infrastructuurMilieu)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingNucleaireVeiligheid2015"
  vindplaats := "Stcrt. 2015, 11080"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2015-11080.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2015, 4, 10⟩
  bekendgemaakt := ⟨2015, 4, 23⟩
  ingang := .op ⟨2015, 5, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingNucleaireVeiligheid2015
