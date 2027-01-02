import Basis.Regeling
import Wetgeving.Rijk.UitvoeringswetAVG.H04.Journalistiek

/-! # Uitvoeringswet Algemene verordening gegevensbescherming -/

namespace Wetgeving.UitvoeringswetAVG

def regeling : Regelingsgegevens where
  naam := "Uitvoeringswet Algemene verordening gegevensbescherming"
  soort := .wet
  id := some "BWBR0040940"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 2018, nummer := "144", link := some "https://zoek.officielebekendmakingen.nl/stb-2018-144.html" }]

end Wetgeving.UitvoeringswetAVG
