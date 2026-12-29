import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Ministerie van Landbouw, Nijverheid en Handel

Bron: Stb. 1922, 606. <https://resolver.kb.nl/resolve?urn=MMKB10:001179002:00149>
-/

namespace Bekendmakingen.OpheffingLandbouwNijverheid1922

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De zorg voor de zaken, waarmede het sub I geneemde Departement was belast, als volgt op te dragen". -/
@[artikel "enig"]
def enig_verdeling : List Verandering :=
  [.taken [.landbouw, .visserij, .rentambten] [.landbouwNijverheidHandel] (.bij .binnenlandseZaken),
   .taken [.handelEnNijverheid, .afvalwater] [.landbouwNijverheidHandel] (.bij .arbeid),
   .taken [.mijnwezen, .scheepvaart, .binnenscheepvaart, .vervoer, .buskruit, .meteorologischInstituut] [.landbouwNijverheidHandel] (.bij .waterstaat),
   .taken [.stormwaarschuwing] [.landbouwNijverheidHandel] (.bij .marine),
   .taken [.oorlogsmaatregelen] [.landbouwNijverheidHandel] (.bij .financien)]

/-- Het besluit: "Op te heffen het Ministerie van Landbouw, Nijverheid en Handel". -/
@[artikel "enig"]
def enig_opheffing : List Verandering :=
  [.opheffing .landbouwNijverheidHandel]

/-- Het besluit: "in dien van Ministerie van Arbeid, Handel en Nijverheid". -/
@[artikel "enig"]
def enig_namen : List Verandering :=
  [.naamswijziging .binnenlandseZaken .binnenlandseZakenLandbouw,
   .naamswijziging .arbeid .arbeidHandelNijverheid]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OpheffingLandbouwNijverheid1922"
  vindplaats := "Stb. 1922, 606"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001179002:00149"
  grondslag := .grondwet 77
  ondertekend := ⟨1922, 11, 24⟩
  bekendgemaakt := ⟨1922, 11, 27⟩
  ingang := .op ⟨1923, 1, 1⟩
  veranderingen := enig_verdeling ++ enig_opheffing ++ enig_namen

end Bekendmakingen.OpheffingLandbouwNijverheid1922
