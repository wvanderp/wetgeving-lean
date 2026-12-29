import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit herindeling van een aantal departementale taken

Bron: Stb. 1982, 613. <https://wetten.overheid.nl/BWBR0003530/1982-11-11>
-/

namespace Bekendmakingen.HerindelingDepartementen1982

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "de naam van het departement van Cultuur, Recreatie en Maatschappelijk Werk te wijzigen in departement van Welzijn, Volksgezondheid en Cultuur". -/
@[artikel "Enig artikel"]
def enig_volksgezondheid : List Verandering :=
  [.naamswijziging .cultuurRecreatieMaatschappelijkWerk .welzijnVolksgezondheidCultuur,
   .taken [.volksgezondheid] [.volksgezondheidMilieuhygiene] (.bij .welzijnVolksgezondheidCultuur)]

/-- Het besluit: "te wijzigen in departement van Volkshuisvesting, Ruimtelijke Ordening en Milieubeheer". -/
@[artikel "Enig artikel"]
def enig_milieu : List Verandering :=
  [.naamswijziging .volkshuisvestingRuimtelijkeOrdening .volkshuisvestingRuimtelijkeOrdeningMilieubeheer,
   .taken [.milieuhygiene] [.volksgezondheidMilieuhygiene] (.bij .volkshuisvestingRuimtelijkeOrdeningMilieubeheer)]

/-- Het besluit: "voorzover daarvoor in het bepaalde onder 1 tot en met 2 geen voorziening is getroffen". -/
@[artikel "Enig artikel"]
def enig_rest : List Verandering :=
  [.alles [.volksgezondheidMilieuhygiene] .welzijnVolksgezondheidCultuur]

/-- Het besluit: "Het departement van Volksgezondheid en Milieuhygiëne op te heffen". -/
@[artikel "Enig artikel"]
def enig_opheffing : List Verandering :=
  [.opheffing .volksgezondheidMilieuhygiene]

/-- Het besluit: "Onze Minister van Landbouw en Visserij te belasten met de zorg voor het Natuurbehoud". -/
@[artikel "Enig artikel"]
def enig_natuurbehoud : List Verandering :=
  [.taken [.natuurbehoud] [.welzijnVolksgezondheidCultuur] (.bij .landbouwVisserij)]

/-- Het besluit: "te belasten met de zorg voor Bijstandszaken". -/
@[artikel "Enig artikel"]
def enig_bijstand : List Verandering :=
  [.taken [.bijstandszaken] [.welzijnVolksgezondheidCultuur] (.bij .socialeZakenWerkgelegenheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingDepartementen1982"
  vindplaats := "Stb. 1982, 613"
  url := "https://wetten.overheid.nl/BWBR0003530/1982-11-11"
  grondslag := .grondwet 86
  ondertekend := ⟨1982, 11, 4⟩
  bekendgemaakt := ⟨1982, 11, 11⟩
  ingang := .op ⟨1982, 11, 4⟩
  veranderingen := enig_volksgezondheid ++ enig_milieu ++ enig_rest ++ enig_opheffing ++ enig_natuurbehoud ++ enig_bijstand

end Bekendmakingen.HerindelingDepartementen1982
