import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling inburgering 2025

Bron: Stcrt. 2025, 23050. <https://zoek.officielebekendmakingen.nl/stcrt-2025-23050.html>
-/

namespace Bekendmakingen.HerindelingInburgering2025

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van inburgering voor zover deze voor 2 juli 2024 was opgedragen aan Onze Minister van Sociale Zaken en Werkgelegenheid". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.inburgering] [.socialeZakenWerkgelegenheid] (.bij .socialeZakenWerkgelegenheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingInburgering2025"
  vindplaats := "Stcrt. 2025, 23050"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2025-23050.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2025, 6, 18⟩
  bekendgemaakt := ⟨2025, 7, 2⟩
  ingang := .terugTot ⟨2025, 6, 19⟩ 2
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingInburgering2025
