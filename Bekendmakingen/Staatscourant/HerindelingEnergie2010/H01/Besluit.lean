import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling energie en de Nederlandse Emissieautoriteit

Bron: Stcrt. 2010, 18531. <https://zoek.officielebekendmakingen.nl/stcrt-2010-18531.html>
-/

namespace Bekendmakingen.HerindelingEnergie2010

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van energie, met inbegrip van kernenergie, de verantwoordelijkheid voor de Kernenergiewet". -/
@[artikel "1"]
def art1_energie : List Verandering :=
  [.taken [.energie, .kernenergiewet, .kernfysischeDienst] [.volkshuisvestingRuimtelijkeOrdeningMilieubeheer] (.bij .economischeZakenLandbouwInnovatie)]

/-- Art. 1: "op het terrein van de Nederlandse Emissieautoriteit". -/
@[artikel "1"]
def art1_emissieautoriteit : List Verandering :=
  [.taken [.emissieautoriteit] [.volkshuisvestingRuimtelijkeOrdeningMilieubeheer] (.bij .infrastructuurMilieu)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingEnergie2010"
  vindplaats := "Stcrt. 2010, 18531"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2010-18531.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2010, 11, 11⟩
  bekendgemaakt := ⟨2010, 11, 25⟩
  ingang := .terugTot ⟨2010, 10, 14⟩ 2
  veranderingen := art1_energie ++ art1_emissieautoriteit

end Bekendmakingen.HerindelingEnergie2010
