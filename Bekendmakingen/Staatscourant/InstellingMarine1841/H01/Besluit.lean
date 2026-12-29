import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herstel van een afzonderlijk Departement van Marine

Bron: Stcrt. 27 oktober 1841. <https://resolver.kb.nl/resolve?urn=ddd:010066978:mpeg21:a0001>
-/

namespace Bekendmakingen.InstellingMarine1841

open Wetgeving Wetgeving.Ministeries

/-- Artikel 1: "Van en met den 1sten Januarij 1842 zal het departement van Marine uitmaken een afzonderlijk departement van algemeen bestuur". Het tweede besluit van die dag noemt wat overblijft het "ministerie van Koloniën". -/
@[artikel "enig"]
def enig_splitsing : List Verandering :=
  [.instelling .marine,
   .naamswijziging .marineKolonien .kolonien]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingMarine1841"
  vindplaats := "Stcrt. 27 oktober 1841"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010066978:mpeg21:a0001"
  grondslag := .nietGenoemd
  ondertekend := ⟨1841, 10, 23⟩
  bekendgemaakt := ⟨1841, 10, 27⟩
  ingang := .op ⟨1842, 1, 1⟩
  veranderingen := enig_splitsing

end Bekendmakingen.InstellingMarine1841
