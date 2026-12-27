import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de opheffing van Landbouw, Nijverheid en Handel in 1922

Bron: Stb. 1922, 606 (titel in de Staatscourant van 27 november 1922). <https://resolver.kb.nl/resolve?urn=MMKB08:000168268:mpeg21:a0002>
-/

namespace Bekendmakingen.VermeldingLandbouwNijverheid1922

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "tot opheffing van het Ministerie van Landbouw, Nijverheid en Handel en tot wijziging van den naam van het Ministerie van Binnenlandsche Zaken en van Arbeid". -/
@[artikel "enig"]
def enig_opheffing : List Verandering :=
  [.naamswijziging .binnenlandseZaken .binnenlandseZakenLandbouw,
   .naamswijziging .arbeid .arbeidHandelNijverheid,
   .opheffing .landbouwNijverheidHandel]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingLandbouwNijverheid1922"
  vindplaats := "Stb. 1922, 606 (titel in de Staatscourant van 27 november 1922)"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000168268:mpeg21:a0002"
  grondslag := .vermelding
  ondertekend := ⟨1922, 11, 24⟩
  bekendgemaakt := ⟨1922, 11, 27⟩
  ingang := .nietBepaald
  veranderingen := enig_opheffing

end Bekendmakingen.VermeldingLandbouwNijverheid1922
