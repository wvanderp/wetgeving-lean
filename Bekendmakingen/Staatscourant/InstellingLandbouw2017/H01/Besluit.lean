import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling ministerie van Landbouw, Natuur en Voedselkwaliteit

Bron: Stcrt. 2017, 62723. <https://zoek.officielebekendmakingen.nl/stcrt-2017-62723.html>
-/

namespace Bekendmakingen.InstellingLandbouw2017

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "Er is een ministerie van Landbouw, Natuur en Voedselkwaliteit". -/
@[artikel "1"]
def art1_instelling : List Verandering :=
  [.instelling .landbouwNatuurVoedselkwaliteit]

/-- Art. 2: "op de terreinen van landbouw, visserij, natuur, voedselkwaliteit en regionale economische ontwikkeling". -/
@[artikel "2"]
def art2_taken : List Verandering :=
  [.taken [.landbouwNatuurVoedsel, .regionaleEconomie] [.economischeZaken] (.bij .landbouwNatuurVoedselkwaliteit)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingLandbouw2017"
  vindplaats := "Stcrt. 2017, 62723"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2017-62723.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2017, 10, 26⟩
  bekendgemaakt := ⟨2017, 11, 3⟩
  ingang := .terugTot ⟨2017, 10, 26⟩ 2
  veranderingen := art1_instelling ++ art2_taken

end Bekendmakingen.InstellingLandbouw2017
