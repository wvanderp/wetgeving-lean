import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit naamswijziging Ministerie van Landbouw, Natuur en Voedselkwaliteit

Bron: Stcrt. 2024, 22495. <https://zoek.officielebekendmakingen.nl/stcrt-2024-22495.html>
-/

namespace Bekendmakingen.NaamswijzigingLandbouw2024

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "te wijzigen in: het Ministerie van Landbouw, Visserij, Voedselzekerheid en Natuur". -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .landbouwNatuurVoedselkwaliteit .landbouwVisserijVoedselzekerheidNatuur]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingLandbouw2024"
  vindplaats := "Stcrt. 2024, 22495"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2024-22495.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2024, 7, 2⟩
  bekendgemaakt := ⟨2024, 7, 4⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingLandbouw2024
