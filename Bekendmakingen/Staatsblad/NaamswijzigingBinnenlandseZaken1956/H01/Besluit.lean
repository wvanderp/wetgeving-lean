import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit toevoeging bezitsvorming en publiekrechtelijke bedrijfsorganisatie aan Binnenlandse Zaken

Bron: Stb. 1956, 518. <https://wetten.overheid.nl/BWBR0002236/1956-11-26>
-/

namespace Bekendmakingen.NaamswijzigingBinnenlandseZaken1956

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "onder wijziging van de naam van dit departement in: Departement van Binnenlandse Zaken, Bezitsvorming en Publiekrechtelijke Bedrijfsorganisatie". -/
@[artikel "Enig artikel"]
def enig_naam : List Verandering :=
  [.naamswijziging .binnenlandseZaken .binnenlandseZakenBezitsvormingPbo,
   .taken [.bezitsvorming, .bedrijfsorganisatie] [] (.bij .binnenlandseZakenBezitsvormingPbo)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingBinnenlandseZaken1956"
  vindplaats := "Stb. 1956, 518"
  url := "https://wetten.overheid.nl/BWBR0002236/1956-11-26"
  grondslag := .grondwet 86
  ondertekend := ⟨1956, 10, 26⟩
  bekendgemaakt := ⟨1956, 11, 6⟩
  ingang := .nietBepaald
  veranderingen := enig_naam

end Bekendmakingen.NaamswijzigingBinnenlandseZaken1956
