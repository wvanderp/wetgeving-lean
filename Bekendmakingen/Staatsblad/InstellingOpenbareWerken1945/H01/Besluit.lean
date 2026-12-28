import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling, wijziging en opheffing van ministeries in juni 1945

Bron: Stb. 1945, F 113. <https://resolver.kb.nl/resolve?urn=MMKB10:001272002:00359>
-/

namespace Bekendmakingen.InstellingOpenbareWerken1945

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "In te stellen een Ministerie van Voedselvoorziening, Landbouw en Visscherij". -/
@[artikel "enig"]
def enig_voedselvoorziening : List Verandering :=
  [.instelling .voedselvoorzieningLandbouwVisserij,
   .taken [.voedselvoorziening, .landbouw, .visserij] [.handelNijverheidLandbouw, .scheepvaartVisserij] (.bij .voedselvoorzieningLandbouwVisserij),
   .naamswijziging .handelNijverheidLandbouw .handelNijverheid,
   .naamswijziging .scheepvaartVisserij .scheepvaart]

/-- Het besluit: "In te stellen een Ministerie van Verkeer en Energie". -/
@[artikel "enig"]
def enig_verkeerEnergie : List Verandering :=
  [.instelling .verkeerEnergie,
   .taken [.vervoer, .energievoorziening, .mijnwezen] [.waterstaatWederopbouw, .socialeZaken] (.bij .verkeerEnergie)]

/-- Het besluit: "In te stellen een Ministerie van Openbare Werken" en "Op te heffen het Ministerie van Waterstaat". -/
@[artikel "enig"]
def enig_openbareWerken : List Verandering :=
  [.instelling .openbareWerken,
   .alles [.waterstaatWederopbouw] .openbareWerken,
   .opheffing .waterstaatWederopbouw]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingOpenbareWerken1945"
  vindplaats := "Stb. 1945, F 113"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001272002:00359"
  grondslag := .grondwet 79
  ondertekend := ⟨1945, 6, 23⟩
  bekendgemaakt := ⟨1945, 6, 23⟩
  ingang := .nietBepaald
  veranderingen := enig_voedselvoorziening ++ enig_verkeerEnergie ++ enig_openbareWerken

end Bekendmakingen.InstellingOpenbareWerken1945
