import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overgang beheersverantwoordelijkheid over het Kabinet voor Nederlands-Antilliaanse en Arubaanse Zaken

Bron: Stb. 1997, 807. <https://wetten.overheid.nl/BWBR0009162/1998-01-01>
-/

namespace Bekendmakingen.OvergangAntilliaanseZaken1997

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "onder de beheersverantwoordelijkheid van Onze Minister van Binnenlandse Zaken en gaat daarmee over naar het ministerie van Binnenlandse Zaken". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.kabinetAntilliaanseZaken] [] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangAntilliaanseZaken1997"
  vindplaats := "Stb. 1997, 807"
  url := "https://wetten.overheid.nl/BWBR0009162/1998-01-01"
  grondslag := .grondwet 44
  ondertekend := ⟨1997, 12, 15⟩
  bekendgemaakt := ⟨1997, 12, 30⟩
  ingang := .op ⟨1998, 1, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.OvergangAntilliaanseZaken1997
