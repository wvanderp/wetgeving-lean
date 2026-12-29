import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de instelling van het Departement van Oorlog in 1941

Bron: Stcrt. 21 november 1945. <https://resolver.kb.nl/resolve?urn=MMKB08:000182441:mpeg21:a0003>
-/

namespace Bekendmakingen.VermeldingOorlog1941

open Wetgeving Wetgeving.Ministeries

/-- Het besluit van 9 november 1945, nr. 55: "Gelet op Ons besluit van 27 Juli 1941 nr. 1, houdende instelling van een Departement van Oorlog". -/
@[artikel "enig"]
def enig_instelling : List Verandering :=
  [.instelling .oorlog]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingOorlog1941"
  vindplaats := "Stcrt. 21 november 1945"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000182441:mpeg21:a0003"
  grondslag := .vermelding
  ondertekend := ⟨1945, 11, 9⟩
  bekendgemaakt := ⟨1945, 11, 21⟩
  ingang := .op ⟨1941, 7, 27⟩
  veranderingen := enig_instelling

end Bekendmakingen.VermeldingOorlog1941
