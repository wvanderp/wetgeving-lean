import Basis.Ministerie
import Basis.Verwijzing

/-!
# Bericht over de instelling van het Ministerie voor het Onderwijs, de Nationale Nijverheid en de Koloniën

Bron: Stcrt. 1818, 71. <https://resolver.kb.nl/resolve?urn=ddd:010051427:mpeg21:a0001>
-/

namespace Bekendmakingen.InstellingOnderwijsNijverheidKolonien1818

open Wetgeving Wetgeving.Ministeries

/-- Het bericht: "is opgedragen een nieuw departement, dat den naam voeren zal van Ministerie voor het Onderwijs, voor de Nationale Nijverheid en voor de Kolonien". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .onderwijsNijverheidKolonien]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingOnderwijsNijverheidKolonien1818"
  vindplaats := "Stcrt. 1818, 71"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010051427:mpeg21:a0001"
  grondslag := .vermelding
  ondertekend := ⟨1818, 3, 19⟩
  bekendgemaakt := ⟨1818, 3, 25⟩
  ingang := .op ⟨1818, 4, 1⟩
  veranderingen := enig_instelling

end Bekendmakingen.InstellingOnderwijsNijverheidKolonien1818
