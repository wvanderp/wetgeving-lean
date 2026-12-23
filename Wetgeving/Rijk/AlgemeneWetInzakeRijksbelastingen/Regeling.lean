import Basis.Regeling
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H05.BezwaarEnBeroep
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H08.Administratie
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H09.Strafbeschikking

/-! # Algemene wet inzake rijksbelastingen -/

namespace Wetgeving.AlgemeneWetInzakeRijksbelastingen

def regeling : Regelingsgegevens where
  naam := "Algemene wet inzake rijksbelastingen"
  soort := .wet
  id := some "BWBR0002320"
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0002320/2024-02-09"

end Wetgeving.AlgemeneWetInzakeRijksbelastingen
