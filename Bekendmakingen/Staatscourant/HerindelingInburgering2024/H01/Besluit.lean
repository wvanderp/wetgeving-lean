import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling inburgering en hersteloperatie Groningen

Bron: Stcrt. 2024, 22504. <https://zoek.officielebekendmakingen.nl/stcrt-2024-22504.html>
-/

namespace Bekendmakingen.HerindelingInburgering2024

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van inburgering". -/
@[artikel "1"]
def art1_inburgering : List Verandering :=
  [.taken [.inburgering] [.socialeZakenWerkgelegenheid] (.bij .justitieVeiligheid)]

/-- Art. 4: "op het terrein van de hersteloperatie Groningen". -/
@[artikel "4"]
def art4_groningen : List Verandering :=
  [.taken [.herstelGroningen] [.economischeZakenKlimaat] (.bij .binnenlandseZakenKoninkrijksrelaties)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingInburgering2024"
  vindplaats := "Stcrt. 2024, 22504"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2024-22504.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2024, 7, 2⟩
  bekendgemaakt := ⟨2024, 7, 4⟩
  ingang := .terugTot ⟨2024, 7, 2⟩ 2
  veranderingen := art1_inburgering ++ art4_groningen

end Bekendmakingen.HerindelingInburgering2024
