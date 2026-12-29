import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Volkshuisvesting en Ruimtelijke Ordening

Bron: Stcrt. 2024, 22499. <https://zoek.officielebekendmakingen.nl/stcrt-2024-22499.html>
-/

namespace Bekendmakingen.InstellingVolkshuisvesting2024

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "Er is een Ministerie van Volkshuisvesting en Ruimtelijke Ordening". -/
@[artikel "1"]
def art1_instelling : List Verandering :=
  [.instelling .volkshuisvestingRuimtelijkeOrdening]

/-- Art. 2: "op het terrein van Volkshuisvesting en Ruimtelijke Ordening". -/
@[artikel "2"]
def art2_taken : List Verandering :=
  [.taken [.volkshuisvestingEnRuimte2024] [.binnenlandseZakenKoninkrijksrelaties] (.bij .volkshuisvestingRuimtelijkeOrdening)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingVolkshuisvesting2024"
  vindplaats := "Stcrt. 2024, 22499"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2024-22499.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2024, 7, 2⟩
  bekendgemaakt := ⟨2024, 7, 4⟩
  ingang := .terugTot ⟨2024, 7, 2⟩ 2
  veranderingen := art1_instelling ++ art2_taken

end Bekendmakingen.InstellingVolkshuisvesting2024
