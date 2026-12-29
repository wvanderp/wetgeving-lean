import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overbrenging Commissie van advies Woonwagenwet naar Binnenlandse Zaken

Bron: Stb. 1985, 291. <https://wetten.overheid.nl/BWBR0003796/1985-05-15>
-/

namespace Bekendmakingen.OvergangWoonwagenwet1985

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De zorg voor de uitvoering van de artikelen 38 tot en met 44 van de Woonwagenwet". -/
@[artikel "Enig"]
def enig_overgang : List Verandering :=
  [.taken [.woonwagenwetCommissie] [.volkshuisvestingRuimtelijkeOrdeningMilieubeheer] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangWoonwagenwet1985"
  vindplaats := "Stb. 1985, 291"
  url := "https://wetten.overheid.nl/BWBR0003796/1985-05-15"
  grondslag := .grondwet 44
  ondertekend := ⟨1985, 5, 17⟩
  bekendgemaakt := ⟨1985, 6, 6⟩
  ingang := .op ⟨1985, 5, 15⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangWoonwagenwet1985
