import Basis.Regeling
import Wetgeving.Rijk.Waterwet.Bijlagen.Dijktrajecten
import Wetgeving.Rijk.Waterwet.H01.Begrippen
import Wetgeving.Rijk.Waterwet.H03.Deltacommissaris
import Wetgeving.Rijk.Waterwet.H04.Deltaprogramma
import Wetgeving.Rijk.Waterwet.H07.Deltafonds
import Wetgeving.Rijk.Waterwet.H07.Dijkversterking
import Wetgeving.Rijk.Waterwet.H07.HeffingDoorHetRijk
import Wetgeving.Rijk.Waterwet.H07.Tarief
import Wetgeving.Rijk.Waterwet.H07.Verontreinigingsheffing
import Wetgeving.Rijk.Waterwet.H10.Slotbepalingen
import Wetgeving.Rijk.Waterwet.Samenhang.Waterschapswet
import Wetgeving.Rijk.Waterwet.Scenarios.DijkOpVoornePutten
import Wetgeving.Rijk.Waterwet.Scenarios.FabriekLoostOpDeOudeMaas
import Wetgeving.Rijk.Waterwet.Verwijzingen

/-! # Waterwet -/

namespace Wetgeving.Waterwet

def regeling : Regelingsgegevens where
  naam := "Waterwet"
  soort := .wet
  id := some "BWBR0025458"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 2009, nummer := "107", link := some "https://zoek.officielebekendmakingen.nl/stb-2009-107.html" }]

end Wetgeving.Waterwet
