import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de instelling van Economische Zaken en Arbeid in 1931

Bron: Stb. 1931, 501 (titel in de Staatscourant van 12 december 1931). <https://resolver.kb.nl/resolve?urn=MMKB08:000163348:mpeg21:a0002>
-/

namespace Bekendmakingen.VermeldingEconomieArbeid1931

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "van de zorg voor de uitvoering van wetten en Koninklijke besluiten betreffende den landbouw . de visscherij en de statistiek, voor zooveel het Departement van Binnenlandsche Zaken en Landbouw thans daarmede belast is, naar dat van Arbeid, Handel en Nijverheid en van de zorg voor de volksgezondheid, de werkloosheidsverzekering en de arbeidsbemiddeling van laatstgenoemd Departement naar het eerstgenoemde en tot naamsverandering van beide Departementen". -/
@[artikel "enig"]
def enig_overdracht : List Verandering :=
  [.naamswijziging .binnenlandseZakenLandbouw .binnenlandseZaken,
   .naamswijziging .arbeidHandelNijverheid .economischeZakenArbeid,
   .taken [.landbouw, .visserij, .statistiek] [.binnenlandseZakenLandbouw] (.bij .economischeZakenArbeid),
   .taken [.volksgezondheid, .werkloosheidsverzekering, .arbeidsbemiddeling] [.arbeidHandelNijverheid] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingEconomieArbeid1931"
  vindplaats := "Stb. 1931, 501 (titel in de Staatscourant van 12 december 1931)"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000163348:mpeg21:a0002"
  grondslag := .vermelding
  ondertekend := ⟨1931, 12, 8⟩
  bekendgemaakt := ⟨1931, 12, 12⟩
  ingang := .op ⟨1932, 5, 1⟩
  veranderingen := enig_overdracht

end Bekendmakingen.VermeldingEconomieArbeid1931
