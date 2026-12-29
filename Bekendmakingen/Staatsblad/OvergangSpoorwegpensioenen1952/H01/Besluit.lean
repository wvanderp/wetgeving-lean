import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overgang pensioenen spoorwegpersoneel

Bron: Stb. 1952, 145. <https://zoek.officielebekendmakingen.nl/stb-1952-145.html>
-/

namespace Bekendmakingen.OvergangSpoorwegpensioenen1952

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De zorg voor de zaken betreffende de pensioenen van het spoorwegpersoneel en zijn weduwen en wezen". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.taken [.spoorwegpensioenen] [.verkeerWaterstaat] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangSpoorwegpensioenen1952"
  vindplaats := "Stb. 1952, 145"
  url := "https://zoek.officielebekendmakingen.nl/stb-1952-145.html"
  grondslag := .grondwet 79
  ondertekend := ⟨1952, 3, 22⟩
  bekendgemaakt := ⟨1952, 4, 1⟩
  ingang := .op ⟨1952, 7, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangSpoorwegpensioenen1952
