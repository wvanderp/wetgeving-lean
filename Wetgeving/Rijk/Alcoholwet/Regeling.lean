import Basis.Regeling
import Wetgeving.Rijk.Alcoholwet.H01.Begrippen
import Wetgeving.Rijk.Alcoholwet.H01.Vergunning

/-! # Alcoholwet -/

namespace Wetgeving.Alcoholwet

def regeling : Regelingsgegevens where
  naam := "Alcoholwet"
  soort := .wet
  id := some "BWBR0002458"
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0002458/2024-02-09"

end Wetgeving.Alcoholwet
