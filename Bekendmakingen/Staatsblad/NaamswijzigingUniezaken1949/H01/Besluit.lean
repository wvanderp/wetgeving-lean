import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Ministerie van Overzeese Gebiedsdelen

Bron: Stb. 1949, J 593. <https://resolver.kb.nl/resolve?urn=MMKB10:001291004:00023>
-/

namespace Bekendmakingen.NaamswijzigingUniezaken1949

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Met ingang van het tijdstip, waarop de souvereiniteit over Indonesië zal worden overgedragen". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .overzeeseGebiedsdelen .uniezakenOverzeeseRijksdelen]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingUniezaken1949"
  vindplaats := "Stb. 1949, J 593"
  url := "https://resolver.kb.nl/resolve?urn=MMKB10:001291004:00023"
  grondslag := .grondwet 79
  ondertekend := ⟨1949, 12, 24⟩
  bekendgemaakt := ⟨1949, 12, 30⟩
  ingang := .op ⟨1949, 12, 27⟩
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingUniezaken1949
