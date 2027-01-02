import Basis.Regeling
import Wetgeving.Rijk.UitvoeringswetHuurprijzenWoonruimte.H03.Huurverhoging

/-! # Uitvoeringswet huurprijzen woonruimte -/

namespace Wetgeving.UitvoeringswetHuurprijzenWoonruimte

def regeling : Regelingsgegevens where
  naam := "Uitvoeringswet huurprijzen woonruimte"
  soort := .wet
  id := some "BWBR0014315"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 2002, nummer := "589", link := some "https://zoek.officielebekendmakingen.nl/stb-2002-589.html" }]

end Wetgeving.UitvoeringswetHuurprijzenWoonruimte
