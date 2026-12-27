import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overdracht werkzaamheden Rijks Geneeskundige Dienst

Bron: Stb. 1952, 636. <https://zoek.officielebekendmakingen.nl/stb-1952-636.html>
-/

namespace Bekendmakingen.OvergangGeneeskundigeDienst1952

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De werkzaamheden van de Rijks Geneeskundige Dienst worden met ingang van 1 Januari 1953 overgedragen aan de zorg van het Hoofd van het Departement van Binnenlandse Zaken". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.rijksGeneeskundigeDienst] [] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangGeneeskundigeDienst1952"
  vindplaats := "Stb. 1952, 636"
  url := "https://zoek.officielebekendmakingen.nl/stb-1952-636.html"
  grondslag := .grondwet 79
  ondertekend := ⟨1952, 12, 13⟩
  bekendgemaakt := ⟨1952, 12, 30⟩
  ingang := .op ⟨1953, 1, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangGeneeskundigeDienst1952
