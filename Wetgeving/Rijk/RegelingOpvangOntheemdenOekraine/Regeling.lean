import Basis.Regeling
import Wetgeving.Rijk.RegelingOpvangOntheemdenOekraine.H01.EigenBijdrage
import Wetgeving.Rijk.RegelingOpvangOntheemdenOekraine.H01.Opvangrecht
import Wetgeving.Rijk.RegelingOpvangOntheemdenOekraine.H01.Toelage
import Wetgeving.Rijk.RegelingOpvangOntheemdenOekraine.Samenhang.TijdelijkeWet
import Wetgeving.Rijk.RegelingOpvangOntheemdenOekraine.Scenarios.WerkloosInDeSporthal

/-! # Regeling opvang ontheemden Oekraïne -/

namespace Wetgeving.RegelingOpvangOntheemdenOekraine

def regeling : Regelingsgegevens where
  naam := "Regeling opvang ontheemden Oekraïne"
  soort := .ministerieleRegeling
  id := some "BWBR0046503"
  toestand := some "2026-08-01"
  bron := some "https://wetten.overheid.nl/BWBR0046503/2026-08-01"

end Wetgeving.RegelingOpvangOntheemdenOekraine
