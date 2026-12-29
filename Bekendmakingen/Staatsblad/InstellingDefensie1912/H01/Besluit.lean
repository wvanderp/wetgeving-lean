import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Departementen van Marine en van Oorlog en instelling Departement van Defensie

Bron: Stb. 1912, 363. <https://resolver.kb.nl/resolve?urn=MMKB08:000170527:mpeg21:a0001>
-/

namespace Bekendmakingen.InstellingDefensie1912

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "In te stellen een Departement van algemeen bestuur, dat den naam zal dragen van Departement van Defensie". -/
@[artikel "enig"]
def enig_samenvoeging : List Verandering :=
  [.instelling .defensie,
   .alles [.marine, .oorlog] .defensie,
   .opheffing .marine,
   .opheffing .oorlog]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingDefensie1912"
  vindplaats := "Stb. 1912, 363"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000170527:mpeg21:a0001"
  grondslag := .grondwet 77
  ondertekend := ⟨1912, 12, 3⟩
  bekendgemaakt := ⟨1913, 1, 9⟩
  ingang := .laterTeBepalen
  veranderingen := enig_samenvoeging

end Bekendmakingen.InstellingDefensie1912
