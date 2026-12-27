import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Departementen van Oorlog en Marine en instelling Departement van Defensie

Bron: Stb. 1920, 759. <https://resolver.kb.nl/resolve?urn=MMKB08:000179145:mpeg21:a0003>
-/

namespace Bekendmakingen.InstellingDefensie1920

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "In te stellen een Departement van algemeen bestuur, dat den naam zal dragen van Departement van Defensie". Het treedt volgens onderdeel V in werking "op een nader door Ons te bepalen datum". Die datum is 1 september 1928: "ingaande 1 September 1928" (koninklijk besluit van 10 augustus 1928 nr. 17, in de Staatscourant van 13 augustus 1928). -/
@[artikel "enig"]
def enig_samenvoeging : List Verandering :=
  [.instelling .defensie,
   .alles [.marine, .oorlog] .defensie,
   .opheffing .marine,
   .opheffing .oorlog]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingDefensie1920"
  vindplaats := "Stb. 1920, 759"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000179145:mpeg21:a0003"
  grondslag := .grondwet 77
  ondertekend := ⟨1920, 9, 27⟩
  bekendgemaakt := ⟨1920, 10, 1⟩
  ingang := .op ⟨1928, 9, 1⟩
  veranderingen := enig_samenvoeging

end Bekendmakingen.InstellingDefensie1920
