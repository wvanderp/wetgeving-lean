import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de overgang van cultuur naar Onderwijs in 1994

Bron: Stb. 1995, 521. <https://zoek.officielebekendmakingen.nl/stb-1995-521.html>
-/

namespace Bekendmakingen.VermeldingOnderwijsCultuur1994

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "overgedragen aan het Ministerie van Onderwijs en Wetenschappen, onder gelijktijdige wijziging van de naam van het Ministerie van Onderwijs en Wetenschappen in het Ministerie van Onderwijs, Cultuur en Wetenschappen". -/
@[artikel "enig"]
def enig_cultuur : List Verandering :=
  [.taken [.cultuur] [.welzijnVolksgezondheidCultuur] (.bij .onderwijsWetenschappen),
   .naamswijziging .onderwijsWetenschappen .onderwijsCultuurWetenschappen]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingOnderwijsCultuur1994"
  vindplaats := "Stb. 1995, 521"
  url := "https://zoek.officielebekendmakingen.nl/stb-1995-521.html"
  grondslag := .vermelding
  ondertekend := ⟨1995, 10, 13⟩
  bekendgemaakt := ⟨1995, 11, 2⟩
  ingang := .op ⟨1994, 8, 22⟩
  veranderingen := enig_cultuur

end Bekendmakingen.VermeldingOnderwijsCultuur1994
