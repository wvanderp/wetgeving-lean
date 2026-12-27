import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling schuldbemiddeling

Bron: Stcrt. 2019, 61404. <https://zoek.officielebekendmakingen.nl/stcrt-2019-61404.html>
-/

namespace Bekendmakingen.HerindelingSchuldbemiddeling2019

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van schuldbemiddeling, met inbegrip van de Wet op het consumentenkrediet". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.schuldbemiddeling] [.economischeZakenKlimaat] (.bij .socialeZakenWerkgelegenheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingSchuldbemiddeling2019"
  vindplaats := "Stcrt. 2019, 61404"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2019-61404.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2019, 10, 31⟩
  bekendgemaakt := ⟨2019, 11, 12⟩
  ingang := .op ⟨2019, 11, 13⟩
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingSchuldbemiddeling2019
