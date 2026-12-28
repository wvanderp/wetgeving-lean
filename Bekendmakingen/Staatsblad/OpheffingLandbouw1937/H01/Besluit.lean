import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Ministerie van Landbouw en Visserij in 1937

Bron: Stb. 1937, 141. <https://resolver.kb.nl/resolve?urn=MMKB10:001253002:00011>
-/

namespace Bekendmakingen.OpheffingLandbouw1937

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Op te heffen het Ministerie van Landbouw en Visscherij" en "met uitzondering van die betreffende de rentambten, op te dragen aan het Hoofd van het Departement van Handel, Nijverheid en Scheepvaart". -/
@[artikel "enig"]
def enig_opheffing : List Verandering :=
  [.taken [.rentambten] [.landbouwVisserij] (.bij .financien),
   .alles [.landbouwVisserij] .handelNijverheidScheepvaart,
   .opheffing .landbouwVisserij]

/-- Het besluit: "de zorg voor de zaken betreffende de volkshuisvesting" en "de zorg voor de zaken betreffende de binnenscheepvaart". -/
@[artikel "enig"]
def enig_overdracht : List Verandering :=
  [.taken [.volkshuisvesting] [.socialeZaken] (.bij .binnenlandseZaken),
   .taken [.binnenscheepvaart] [.handelNijverheidScheepvaart] (.bij .waterstaat)]

/-- Het besluit: "Nijverheid en Scheepvaart, te wijzigen in dien van Ministerie van Economische Zaken". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .handelNijverheidScheepvaart .economischeZaken]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OpheffingLandbouw1937"
  vindplaats := "Stb. 1937, 141"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001253002:00011"
  grondslag := .grondwet 77
  ondertekend := ⟨1937, 7, 9⟩
  bekendgemaakt := ⟨1937, 7, 13⟩
  ingang := .op ⟨1937, 7, 15⟩
  veranderingen := enig_opheffing ++ enig_overdracht ++ enig_naam

end Bekendmakingen.OpheffingLandbouw1937
