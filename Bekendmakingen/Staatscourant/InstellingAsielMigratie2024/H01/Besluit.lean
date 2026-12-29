import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling Ministerie van Asiel en Migratie

Bron: Stcrt. 2024, 22497. <https://zoek.officielebekendmakingen.nl/stcrt-2024-22497.html>
-/

namespace Bekendmakingen.InstellingAsielMigratie2024

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "Er is een Ministerie van Asiel en Migratie". -/
@[artikel "1"]
def art1_instelling : List Verandering :=
  [.instelling .asielMigratie]

/-- Art. 2: "op het terrein van asiel en migratie". -/
@[artikel "2"]
def art2_taken : List Verandering :=
  [.taken [.asielEnMigratie] [.justitieVeiligheid] (.bij .asielMigratie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingAsielMigratie2024"
  vindplaats := "Stcrt. 2024, 22497"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2024-22497.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2024, 7, 2⟩
  bekendgemaakt := ⟨2024, 7, 4⟩
  ingang := .terugTot ⟨2024, 7, 2⟩ 2
  veranderingen := art1_instelling ++ art2_taken

end Bekendmakingen.InstellingAsielMigratie2024
