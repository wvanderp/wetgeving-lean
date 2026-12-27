import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de naamswijziging tot Volksgezondheid, Welzijn en Sport in 1994

Bron: Stcrt. 2004, 35. <https://zoek.officielebekendmakingen.nl/stcrt-2004-35-p19-SC63762.html>
-/

namespace Bekendmakingen.VermeldingVolksgezondheid1994

open Wetgeving Wetgeving.Ministeries

/-- De vermelding: "De instelling van het ministerie van Volksgezondheid, Welzijn en Sport (VWS) in 1994 (KB d.d. 22-8-1994, nr. 006521;
Stcrt. 1994, 166) was het gevolg van het overgaan van de cultuurpoot naar het hernoemde ministerie van Onderwijs, Cultuur en Wetenschappen.
Sport kreeg een meer prominente plaats binnen het overgebleven ministerie." Wij lezen dit als een nieuwe naam voor Welzijn, Volksgezondheid en
Cultuur. -/
@[artikel "enig"]
def enig_naam : List Verandering :=
  [.naamswijziging .welzijnVolksgezondheidCultuur .volksgezondheidWelzijnSport]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingVolksgezondheid1994"
  vindplaats := "Stcrt. 2004, 35"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2004-35-p19-SC63762.html"
  grondslag := .vermelding
  ondertekend := ⟨2003, 11, 25⟩
  bekendgemaakt := ⟨2004, 2, 20⟩
  ingang := .op ⟨1994, 8, 22⟩
  veranderingen := enig_naam

end Bekendmakingen.VermeldingVolksgezondheid1994
