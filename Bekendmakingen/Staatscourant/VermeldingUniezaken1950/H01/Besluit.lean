import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de naamswijziging in Uniezaken en Overzeese Rijksdelen in 1949

Bron: Stcrt. 15 december 1950. <https://resolver.kb.nl/resolve?urn=MMKB08:000167697:mpeg21:a0001>
-/

namespace Bekendmakingen.VermeldingUniezaken1950

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "naamsverandering Ministerie van Overzeese Gebiedsdelen in Ministerie voor Uniezaken en Overzeese Rijksdelen". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .overzeeseGebiedsdelen .uniezakenOverzeeseRijksdelen]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingUniezaken1950"
  vindplaats := "Stcrt. 15 december 1950"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000167697:mpeg21:a0001"
  grondslag := .vermelding
  ondertekend := ⟨1950, 11, 24⟩
  bekendgemaakt := ⟨1950, 12, 15⟩
  ingang := .op ⟨1949, 12, 24⟩
  veranderingen := enig_naam

end Bekendmakingen.VermeldingUniezaken1950
