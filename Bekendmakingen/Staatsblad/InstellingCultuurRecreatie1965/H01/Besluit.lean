import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit instelling departement van Cultuur, Recreatie en Maatschappelijk Werk

Bron: Stb. 1965, 146. <https://wetten.overheid.nl/BWBR0002486/1965-05-13>
-/

namespace Bekendmakingen.InstellingCultuurRecreatie1965

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "in te stellen een departement van Cultuur, Recreatie en Maatschappelijk Werk". -/
@[artikel "Enig artikel"]
def enig_instelling : List Verandering :=
  [.instelling .cultuurRecreatieMaatschappelijkWerk,
   .alles [.maatschappelijkWerk] .cultuurRecreatieMaatschappelijkWerk,
   .taken [.kunstenEnRecreatie] [.onderwijsKunstenWetenschappen] (.bij .cultuurRecreatieMaatschappelijkWerk)]

/-- Het besluit: "het departement van Maatschappelijk Werk op te heffen". -/
@[artikel "Enig artikel"]
def enig_opheffing : List Verandering :=
  [.opheffing .maatschappelijkWerk]

/-- Het besluit: "de naam van het departement van Onderwijs, Kunsten en Wetenschappen te wijzigen in: departement van Onderwijs en Wetenschappen". -/
@[artikel "Enig artikel"]
def enig_onderwijs : List Verandering :=
  [.naamswijziging .onderwijsKunstenWetenschappen .onderwijsWetenschappen]

/-- Het besluit: "de naam van het departement van Volkshuisvesting en Bouwnijverheid te wijzigen in: departement van Volkshuisvesting en Ruimtelijke Ordening". -/
@[artikel "Enig artikel"]
def enig_volkshuisvesting : List Verandering :=
  [.naamswijziging .volkshuisvestingBouwnijverheid .volkshuisvestingRuimtelijkeOrdening]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "InstellingCultuurRecreatie1965"
  vindplaats := "Stb. 1965, 146"
  url := "https://wetten.overheid.nl/BWBR0002486/1965-05-13"
  grondslag := .grondwet 86
  ondertekend := ⟨1965, 4, 14⟩
  bekendgemaakt := ⟨1965, 4, 23⟩
  ingang := .nietBepaald
  veranderingen := enig_instelling ++ enig_opheffing ++ enig_onderwijs ++ enig_volkshuisvesting

end Bekendmakingen.InstellingCultuurRecreatie1965
