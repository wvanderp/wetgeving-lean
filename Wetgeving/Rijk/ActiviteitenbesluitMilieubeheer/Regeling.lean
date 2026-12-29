import Basis.Regeling
import Wetgeving.Rijk.ActiviteitenbesluitMilieubeheer.H01.Begrippen
import Wetgeving.Rijk.ActiviteitenbesluitMilieubeheer.H02.Geluid
import Wetgeving.Rijk.ActiviteitenbesluitMilieubeheer.H03.Sportverlichting

/-! # Activiteitenbesluit milieubeheer -/

namespace Wetgeving.ActiviteitenbesluitMilieubeheer

def regeling : Regelingsgegevens where
  naam := "Activiteitenbesluit milieubeheer"
  soort := .amvb
  id := some "BWBR0022762"
  vervallen := some "2024-01-01"
  toestand := some "2023-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0022762/2023-12-31"
  staatsblad := [{ jaar := 2007, nummer := "415", link := some "https://zoek.officielebekendmakingen.nl/stb-2007-415.html" }]

end Wetgeving.ActiviteitenbesluitMilieubeheer
