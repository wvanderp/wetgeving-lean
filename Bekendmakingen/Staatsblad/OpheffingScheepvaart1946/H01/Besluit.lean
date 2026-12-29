import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing en taakverdeling van ministeries in 1946

Bron: Stb. 1946, G 186. <https://resolver.kb.nl/resolve?urn=MMKB10:001273003:00211>
-/

namespace Bekendmakingen.OpheffingScheepvaart1946

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Op te heffen het Ministerie voor Algemeene Oorlogvoering van het Koninkrijk" en "Op te heffen het Ministerie van Scheepvaart". -/
@[artikel "enig"]
def enig_opheffing : List Verandering :=
  [.opheffing .algemeneOorlogvoering,
   .opheffing .scheepvaart]

/-- Het besluit: "Den naam van het Ministerie van Handel en Nijverheid te wijzigen in dien van Ministerie van Economische Zaken". -/
@[artikel "enig"]
def enig_namen : List Verandering :=
  [.naamswijziging .verkeerEnergie .verkeer,
   .naamswijziging .handelNijverheid .economischeZaken]

/-- Het besluit: "De zorg voor de zaken betreffende de scheepvaart op te dragen aan het Hoofd van het Departement van Verkeer" en "De zorg voor de zaken van het mijnwezen en van de energievoorziening". -/
@[artikel "enig"]
def enig_taken : List Verandering :=
  [.taken [.telecommunicatieEnPost] [.binnenlandseZaken] (.bij .verkeer),
   .taken [.scheepvaart] [] (.bij .verkeer),
   .taken [.mijnwezen, .energievoorziening] [.verkeer] (.bij .economischeZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OpheffingScheepvaart1946"
  vindplaats := "Stb. 1946, G 186"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001273003:00211"
  grondslag := .grondwet 79
  ondertekend := ⟨1946, 7, 18⟩
  bekendgemaakt := ⟨1946, 7, 26⟩
  ingang := .op ⟨1946, 7, 3⟩
  veranderingen := enig_opheffing ++ enig_namen ++ enig_taken

end Bekendmakingen.OpheffingScheepvaart1946
