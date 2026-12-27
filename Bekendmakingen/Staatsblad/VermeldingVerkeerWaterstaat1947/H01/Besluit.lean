import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van het besluit over Verkeer en Waterstaat van 1947

Bron: Stb. H 63, zoals vermeld in de Nederlandsche Staatscourant van 11 maart 1947. <https://resolver.kb.nl/resolve?urn=MMKB08:000165015:mpeg21:a0003>
-/

namespace Bekendmakingen.VermeldingVerkeerWaterstaat1947

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "houdende naamswijziging van de Departementen van Verkeer en van Openbare Werken en Wederopbouw". -/
@[artikel "enig"]
def enig_namen : List Verandering :=
  [.naamswijziging .verkeer .verkeerWaterstaat,
   .naamswijziging .openbareWerkenWederopbouw .wederopbouwVolkshuisvesting]

/-- Het besluit als geheel, met zijn datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingVerkeerWaterstaat1947"
  vindplaats := "Stb. H 63"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000165015:mpeg21:a0003"
  grondslag := .vermelding
  ondertekend := ⟨1947, 2, 28⟩
  bekendgemaakt := ⟨1947, 3, 11⟩
  ingang := .nietBepaald
  veranderingen := enig_namen

end Bekendmakingen.VermeldingVerkeerWaterstaat1947
