import Basis.Regeling
import Wetgeving.Rijk.Telecommunicatiewet.H01.Nummer
import Wetgeving.Rijk.Telecommunicatiewet.H05.Kabels
import Wetgeving.Rijk.Telecommunicatiewet.H07a.Toegankelijkheid
import Wetgeving.Rijk.Telecommunicatiewet.H13.Medewerking
import Wetgeving.Rijk.Telecommunicatiewet.Samenhang.EIDAS
import Wetgeving.Rijk.Telecommunicatiewet.Samenhang.Strafvordering
import Wetgeving.Rijk.Telecommunicatiewet.Verwijzingen

/-! # Telecommunicatiewet -/

namespace Wetgeving.Telecommunicatiewet

def regeling : Regelingsgegevens where
  naam := "Telecommunicatiewet"
  soort := .wet
  id := some "BWBR0009950"
  toestand := some "2026-08-15"
  bron := some "https://wetten.overheid.nl/BWBR0009950/2026-08-15"
  staatsblad := [{ jaar := 1998, nummer := "610", link := some "https://zoek.officielebekendmakingen.nl/stb-1998-610.html" }]

end Wetgeving.Telecommunicatiewet
