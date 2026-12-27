import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit intrekking instelling Departement van Defensie

Bron: Stb. 1914, 363. <https://resolver.kb.nl/resolve?urn=MMKB08:000177160:mpeg21:a0001>
-/

namespace Bekendmakingen.IntrekkingDefensie1914

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "in te trekken Ons besluit van 3 December 1912". -/
@[artikel "enig"]
def enig_intrekking : List Verandering :=
  [.intrekking "InstellingDefensie1912"]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "IntrekkingDefensie1914"
  vindplaats := "Stb. 1914, 363"
  url := "https://resolver.kb.nl/resolve?urn=MMKB08:000177160:mpeg21:a0001"
  grondslag := .nietGenoemd
  ondertekend := ⟨1914, 3, 26⟩
  bekendgemaakt := ⟨1914, 5, 14⟩
  ingang := .nietBepaald
  veranderingen := enig_intrekking

end Bekendmakingen.IntrekkingDefensie1914
