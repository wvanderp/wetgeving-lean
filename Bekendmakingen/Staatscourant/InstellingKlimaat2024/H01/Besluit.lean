import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Klimaat en Groene Groei

Bron: Stcrt. 2024, 22500. <https://zoek.officielebekendmakingen.nl/stcrt-2024-22500.html>
-/

namespace Bekendmakingen.InstellingKlimaat2024

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "Er is een Ministerie van Klimaat en Groene Groei". -/
@[artikel "1"]
def art1_instelling : List Verandering :=
  [.instelling .klimaatGroeneGroei]

/-- Art. 2: "op het terrein van Klimaat en Groene Groei". -/
@[artikel "2"]
def art2_taken : List Verandering :=
  [.taken [.klimaatEnGroeneGroei] [.economischeZakenKlimaat] (.bij .klimaatGroeneGroei)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingKlimaat2024"
  vindplaats := "Stcrt. 2024, 22500"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2024-22500.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2024, 7, 2⟩
  bekendgemaakt := ⟨2024, 7, 4⟩
  ingang := .terugTot ⟨2024, 7, 2⟩ 2
  veranderingen := art1_instelling ++ art2_taken

end Bekendmakingen.InstellingKlimaat2024
