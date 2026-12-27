import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit wijziging taakverdeling, samenvoeging en naamswijziging van departementen

Bron: Stb. 1959, 170. <https://wetten.overheid.nl/BWBR0002317/1959-06-18>
-/

namespace Bekendmakingen.SamenvoegingDefensie1959

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "onder te brengen bij het Departement van Algemene Zaken". -/
@[artikel "enig"]
def enig_bedrijfsorganisatie : List Verandering :=
  [.taken [.bezitsvorming, .bedrijfsorganisatie] [] (.bij .algemeneZaken)]

/-- Het besluit: "te wijzigen in: Departement van Binnenlandse Zaken". -/
@[artikel "enig"]
def enig_binnenlandseZaken : List Verandering :=
  [.naamswijziging .binnenlandseZakenBezitsvormingPbo .binnenlandseZaken]

/-- Het besluit: "De Departementen van Oorlog en van Marine samen te voegen tot het Departement van Defensie". -/
@[artikel "enig"]
def enig_defensie : List Verandering :=
  [.instelling .defensie,
   .alles [.oorlog, .marine] .defensie,
   .opheffing .oorlog,
   .opheffing .marine]

/-- Het besluit: "De naam van het Departement van Landbouw, Visserij en Voedselvoorziening te wijzigen in: Departement van Landbouw en Visserij". -/
@[artikel "enig"]
def enig_landbouw : List Verandering :=
  [.naamswijziging .landbouwVisserijVoedselvoorziening .landbouwVisserij]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "SamenvoegingDefensie1959"
  vindplaats := "Stb. 1959, 170"
  url := "https://wetten.overheid.nl/BWBR0002317/1959-06-18"
  grondslag := .grondwet 86
  ondertekend := ⟨1959, 5, 19⟩
  bekendgemaakt := ⟨1959, 5, 29⟩
  ingang := .nietBepaald
  veranderingen := enig_bedrijfsorganisatie ++ enig_binnenlandseZaken ++ enig_defensie ++ enig_landbouw

end Bekendmakingen.SamenvoegingDefensie1959
