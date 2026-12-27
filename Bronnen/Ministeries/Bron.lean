import Basis.Regeling
import Bronnen.Ministeries.H01.Bewijzen
import Bronnen.Ministeries.H01.Geschiedenis
import Bronnen.Ministeries.H01.Uitvoer

/-! # Geschiedenis van de ministeries -/

namespace Bronnen.Ministeries

open Wetgeving

def regeling : Regelingsgegevens where
  naam := "Geschiedenis van de ministeries"
  soort := .overig
  bron := some "https://zoek.officielebekendmakingen.nl"

end Bronnen.Ministeries
