import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overdracht taak verbindingsbeveiliging

Bron: Stb. 2000, 581. <https://zoek.officielebekendmakingen.nl/stb-2000-581.html>
-/

namespace Bekendmakingen.OvergangVerbindingsbeveiliging2000

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "wordt overgebracht van het Ministerie van Buitenlandse Zaken naar het Ministerie van Binnenlandse Zaken en Koninkrijksrelaties". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.verbindingsbeveiliging] [.buitenlandseZaken] (.bij .binnenlandseZakenKoninkrijksrelaties)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangVerbindingsbeveiliging2000"
  vindplaats := "Stb. 2000, 581"
  url := "https://zoek.officielebekendmakingen.nl/stb-2000-581.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2000, 12, 13⟩
  bekendgemaakt := ⟨2000, 12, 27⟩
  ingang := .op ⟨2001, 1, 1⟩
  veranderingen := art1_overgang

end Bekendmakingen.OvergangVerbindingsbeveiliging2000
