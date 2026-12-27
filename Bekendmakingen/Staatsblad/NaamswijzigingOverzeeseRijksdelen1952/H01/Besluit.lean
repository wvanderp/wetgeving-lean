import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit wijziging naam Departement voor Uniezaken en Overzeese Rijksdelen

Bron: Stb. 1952, 551. <https://wetten.overheid.nl/BWBR0002102/1953-01-01>
-/

namespace Bekendmakingen.NaamswijzigingOverzeeseRijksdelen1952

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Aan Onze Minister van Buitenlandse Zaken over te dragen de zorg voor alle aangelegenheden betreffende de Nederlands-Indonesische Unie". -/
@[artikel "onbenoemd"]
def enig_overdracht : List Verandering :=
  [.taken [.nederlandsIndonesischeUnie] [.uniezakenOverzeeseRijksdelen] (.bij .buitenlandseZaken),
   .taken [.indonesischeWeduwenpensioenen] [.uniezakenOverzeeseRijksdelen] (.bij .binnenlandseZaken),
   .taken [.cultureleBetrekkingenIndonesie] [.uniezakenOverzeeseRijksdelen] (.bij .onderwijsKunstenWetenschappen),
   .taken [.financieleBetrekkingenIndonesie] [.uniezakenOverzeeseRijksdelen] (.bij .financien),
   .taken [.economischeBetrekkingenIndonesie] [.uniezakenOverzeeseRijksdelen] (.bij .economischeZaken)]

/-- Het besluit: "de naam van het Departement voor Uniezaken en Overzeese Rijksdelen te wijzigen in die van Departement van Overzeese Rijksdelen". -/
@[artikel "onbenoemd"]
def enig_naam : List Verandering :=
  [.naamswijziging .uniezakenOverzeeseRijksdelen .overzeeseRijksdelen]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "NaamswijzigingOverzeeseRijksdelen1952"
  vindplaats := "Stb. 1952, 551"
  url := "https://wetten.overheid.nl/BWBR0002102/1953-01-01"
  grondslag := .grondwet 79
  ondertekend := ⟨1952, 11, 7⟩
  bekendgemaakt := ⟨1952, 11, 11⟩
  ingang := .op ⟨1953, 1, 1⟩
  veranderingen := enig_overdracht ++ enig_naam

end Bekendmakingen.NaamswijzigingOverzeeseRijksdelen1952
