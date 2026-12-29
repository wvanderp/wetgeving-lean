import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit overdracht van landbouw en volksgezondheid en naam Ministerie van Economische Zaken en Arbeid

Bron: Stb. 1931, 501. <https://resolver.kb.nl/resolve?urn=MMKB10:001224001:00339>
-/

namespace Bekendmakingen.NaamswijzigingEconomieArbeid1931

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Over te dragen van het Hoofd van het Departement van Binnenlandsche Zaken en Landbouw naar het Hoofd van het Departement van Arbeid, Handel en Nijverheid". -/
@[artikel "enig"]
def enig_naarArbeid : List Verandering :=
  [.taken [.landbouw, .visserij, .statistiek, .rentambten] [.binnenlandseZakenLandbouw] (.bij .arbeidHandelNijverheid)]

/-- Het besluit: "Over te dragen van het Hoofd van het Departement van Arbeid, Handel en Nijverheid naar het Hoofd van het Departement van Binnenlandsche Zaken en Landbouw". -/
@[artikel "enig"]
def enig_naarBinnenlandseZaken : List Verandering :=
  [.taken [.volksgezondheid, .volkshuisvesting, .werkloosheidsverzekering, .arbeidsbemiddeling] [.arbeidHandelNijverheid] (.bij .binnenlandseZakenLandbouw)]

/-- Het besluit: "in dien van Ministerie van Economische Zaken en Arbeid". -/
@[artikel "enig"]
def enig_namen : List Verandering :=
  [.naamswijziging .binnenlandseZakenLandbouw .binnenlandseZaken,
   .naamswijziging .arbeidHandelNijverheid .economischeZakenArbeid]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingEconomieArbeid1931"
  vindplaats := "Stb. 1931, 501"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001224001:00339"
  grondslag := .grondwet 77
  ondertekend := ⟨1931, 12, 8⟩
  bekendgemaakt := ⟨1931, 12, 14⟩
  ingang := .op ⟨1932, 5, 1⟩
  veranderingen := enig_naarArbeid ++ enig_naarBinnenlandseZaken ++ enig_namen

end Bekendmakingen.NaamswijzigingEconomieArbeid1931
