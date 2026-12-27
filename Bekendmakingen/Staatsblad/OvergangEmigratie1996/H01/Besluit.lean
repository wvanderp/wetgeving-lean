import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling departementale taken (Biza)

Bron: Stb. 1996, 678. <https://wetten.overheid.nl/BWBR0008430/1997-01-01>
-/

namespace Bekendmakingen.OvergangEmigratie1996

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "de zorg voor het beleid en de regelgeving gebaseerd op artikel 28 van de Emigratiewet". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.emigratie] [.socialeZakenWerkgelegenheid] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangEmigratie1996"
  vindplaats := "Stb. 1996, 678"
  url := "https://wetten.overheid.nl/BWBR0008430/1997-01-01"
  grondslag := .grondwet 44
  ondertekend := ⟨1996, 12, 14⟩
  bekendgemaakt := ⟨1996, 12, 23⟩
  ingang := .op ⟨1997, 1, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.OvergangEmigratie1996
