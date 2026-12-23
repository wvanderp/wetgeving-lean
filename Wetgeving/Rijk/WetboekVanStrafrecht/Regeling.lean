import Basis.Regeling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GevaarEnVernieling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GeweldZedenMensenhandel
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.Overtredingen

/-! # Wetboek van Strafrecht -/

namespace Wetgeving.WetboekVanStrafrecht

def regeling : Regelingsgegevens where
  naam := "Wetboek van Strafrecht"
  soort := .wet
  id := some "BWBR0001854"
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0001854/2024-02-09"

end Wetgeving.WetboekVanStrafrecht
