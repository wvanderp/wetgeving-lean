import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit regeling overdracht zorg voor reiswezen van Financiën aan Binnenlandse Zaken

Bron: Stb. 1959, 482. <https://wetten.overheid.nl/BWBR0002335/1959-12-31>
-/

namespace Bekendmakingen.OvergangReiswezen1959

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "wordt overgedragen van Onze Minister van Financiën aan Onze Minister van Binnenlandse Zaken". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.reiswezen] [.financien] (.bij .binnenlandseZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangReiswezen1959"
  vindplaats := "Stb. 1959, 482"
  url := "https://wetten.overheid.nl/BWBR0002335/1959-12-31"
  grondslag := .grondwet 86
  ondertekend := ⟨1959, 12, 4⟩
  bekendgemaakt := ⟨1959, 12, 29⟩
  ingang := .op ⟨1959, 12, 31⟩
  veranderingen := art1_overgang

end Bekendmakingen.OvergangReiswezen1959
