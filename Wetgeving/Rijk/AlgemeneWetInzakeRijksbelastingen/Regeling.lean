import Basis.Regeling
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H01.Begrippen
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H05.BezwaarEnBeroep
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H05.HogerBeroep
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H08.Administratie
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H09.Strafbeschikking
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.Samenhang.Horen

/-! # Algemene wet inzake rijksbelastingen -/

namespace Wetgeving.AlgemeneWetInzakeRijksbelastingen

def regeling : Regelingsgegevens where
  naam := "Algemene wet inzake rijksbelastingen"
  soort := .wet
  id := some "BWBR0002320"
  toestand := some "2026-10-01"
  bron := some "https://wetten.overheid.nl/BWBR0002320/2026-10-01"
  staatsblad := [{ jaar := 1959, nummer := "301" }]

end Wetgeving.AlgemeneWetInzakeRijksbelastingen
