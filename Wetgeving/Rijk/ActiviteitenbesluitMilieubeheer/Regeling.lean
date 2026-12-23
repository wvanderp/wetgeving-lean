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
  toestand := some "2023-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0022762/2023-12-31"

end Wetgeving.ActiviteitenbesluitMilieubeheer
