import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Departementen van Verkeer en van Openbare Werken en Wederopbouw

Bron: Stb. 1947, H 63. <https://resolver.kb.nl/resolve?urn=MMKB10:001276002:00441>
-/

namespace Bekendmakingen.NaamswijzigingVerkeer1947

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Den naam van het Ministerie van Verkeer te wijzigen in dien van: Ministerie van Verkeer en Waterstaat". -/
@[artikel "enig"]
def enig_namen : List Verandering :=
  [.naamswijziging .verkeer .verkeerWaterstaat,
   .naamswijziging .openbareWerkenWederopbouw .wederopbouwVolkshuisvesting]

/-- Het besluit: "De zorg voor de zaken van den Waterstaat" en "tijdelijk over te dragen aan het Hoofd van het Departement van Openbare Werken en Wederopbouw". -/
@[artikel "enig"]
def enig_taken : List Verandering :=
  [.taken [.waterstaatEnVervoer] [.openbareWerkenWederopbouw] (.bij .verkeerWaterstaat),
   .taken [.telecommunicatieEnPost] [.verkeerWaterstaat] (.bij .wederopbouwVolkshuisvesting)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingVerkeer1947"
  vindplaats := "Stb. 1947, H 63"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001276002:00441"
  grondslag := .grondwet 79
  ondertekend := ⟨1947, 2, 28⟩
  bekendgemaakt := ⟨1947, 3, 11⟩
  ingang := .nietBepaald
  veranderingen := enig_namen ++ enig_taken

end Bekendmakingen.NaamswijzigingVerkeer1947
