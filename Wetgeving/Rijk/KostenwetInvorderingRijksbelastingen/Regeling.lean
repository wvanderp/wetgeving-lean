import Basis.Regeling
import Wetgeving.Rijk.KostenwetInvorderingRijksbelastingen.H01.Kosten
import Wetgeving.Rijk.KostenwetInvorderingRijksbelastingen.Samenhang.Invorderingswet

/-! # Kostenwet invordering rijksbelastingen -/

namespace Wetgeving.KostenwetInvorderingRijksbelastingen

def regeling : Regelingsgegevens where
  naam := "Kostenwet invordering rijksbelastingen"
  soort := .wet
  id := some "BWBR0002645"
  toestand := some "2026-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0002645/2026-01-01"

end Wetgeving.KostenwetInvorderingRijksbelastingen
