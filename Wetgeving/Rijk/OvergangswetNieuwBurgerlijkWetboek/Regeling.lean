import Basis.Regeling
import Wetgeving.Rijk.OvergangswetNieuwBurgerlijkWetboek.Titel4.Verpandingsverboden
import Wetgeving.Rijk.OvergangswetNieuwBurgerlijkWetboek.Titel7.Producten
import Wetgeving.Rijk.OvergangswetNieuwBurgerlijkWetboek.Titel7.Servicekosten

/-! # Overgangswet nieuw Burgerlijk Wetboek -/

namespace Wetgeving.OvergangswetNieuwBurgerlijkWetboek

def regeling : Regelingsgegevens where
  naam := "Overgangswet nieuw Burgerlijk Wetboek"
  soort := .wet
  id := some "BWBR0002565"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 1969, nummer := "167", link := some "https://zoek.officielebekendmakingen.nl/stb-1969-167.html" }]

end Wetgeving.OvergangswetNieuwBurgerlijkWetboek
