import Basis.Regeling
import Wetgeving.Rijk.Grondwet.H01.Grondrechten
import Wetgeving.Rijk.Grondwet.H06.Rechtspraak

/-! # Grondwet -/

namespace Wetgeving.Grondwet

def regeling : Regelingsgegevens where
  naam := "Grondwet"
  soort := .grondwet
  id := some "BWBR0001840"
  toestand := some "2023-02-22"
  bron := some "https://wetten.overheid.nl/BWBR0001840/2024-02-09"

end Wetgeving.Grondwet
