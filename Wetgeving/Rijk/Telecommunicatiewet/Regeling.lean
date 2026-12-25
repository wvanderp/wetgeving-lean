import Basis.Regeling
import Wetgeving.Rijk.Telecommunicatiewet.H01.Nummer
import Wetgeving.Rijk.Telecommunicatiewet.H05.Kabels

/-! # Telecommunicatiewet -/

namespace Wetgeving.Telecommunicatiewet

def regeling : Regelingsgegevens where
  naam := "Telecommunicatiewet"
  soort := .wet
  id := some "BWBR0009950"
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0009950/2024-02-09"

end Wetgeving.Telecommunicatiewet
