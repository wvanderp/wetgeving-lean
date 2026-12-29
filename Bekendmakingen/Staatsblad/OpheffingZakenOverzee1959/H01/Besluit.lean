import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Departement van Zaken Overzee

Bron: Stb. 1959, 312. <https://wetten.overheid.nl/BWBR0002324/1963-07-24>
-/

namespace Bekendmakingen.OpheffingZakenOverzee1959

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Aan Onze Minister van Defensie wordt overgedragen de zorg voor de aangelegenheden betreffende het Koninklijk Militair Invalidenhuis op Bronbeek nabij Arnhem". -/
@[artikel "Enig artikel"]
def enig_overdracht : List Verandering :=
  [.taken [.coordinatieSurinameAntillen] [.zakenOverzee] (.los .viceMinisterPresident),
   .taken [.nieuwGuinea] [.zakenOverzee] (.bij .binnenlandseZaken),
   .taken [.bronbeek] [.zakenOverzee] (.bij .defensie)]

/-- Het besluit: "Het Departement van Zaken Overzee wordt opgeheven". -/
@[artikel "Enig artikel"]
def enig_opheffing : List Verandering :=
  [.opheffing .zakenOverzee]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OpheffingZakenOverzee1959"
  vindplaats := "Stb. 1959, 312"
  url := "https://wetten.overheid.nl/BWBR0002324/1963-07-24"
  grondslag := .grondwet 86
  ondertekend := ⟨1959, 8, 18⟩
  bekendgemaakt := ⟨1959, 9, 4⟩
  ingang := .op ⟨1959, 9, 1⟩
  veranderingen := enig_overdracht ++ enig_opheffing

end Bekendmakingen.OpheffingZakenOverzee1959
