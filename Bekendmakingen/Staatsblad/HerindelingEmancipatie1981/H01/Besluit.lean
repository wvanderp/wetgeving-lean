import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overdracht coördinatie emancipatiebeleid naar Sociale Zaken en Werkgelegenheid

Bron: Stb. 1981, 758. <https://zoek.officielebekendmakingen.nl/stb-1981-758.html>
-/

namespace Bekendmakingen.HerindelingEmancipatie1981

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "over naar het Departement van Sociale Zaken en Werkgelegenheid". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.emancipatie] [.cultuurRecreatieMaatschappelijkWerk] (.bij .socialeZakenWerkgelegenheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingEmancipatie1981"
  vindplaats := "Stb. 1981, 758"
  url := "https://zoek.officielebekendmakingen.nl/stb-1981-758.html"
  grondslag := .grondwet 86
  ondertekend := ⟨1981, 12, 2⟩
  bekendgemaakt := ⟨1981, 12, 29⟩
  ingang := .op ⟨1981, 9, 11⟩
  veranderingen := enig_overgang

end Bekendmakingen.HerindelingEmancipatie1981
