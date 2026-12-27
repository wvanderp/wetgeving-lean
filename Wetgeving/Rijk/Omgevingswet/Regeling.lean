import Basis.Regeling
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen
import Wetgeving.Rijk.Omgevingswet.H02.Omgevingsplan
import Wetgeving.Rijk.Omgevingswet.H02.Waterkeringen
import Wetgeving.Rijk.Omgevingswet.H02.Waterschap
import Wetgeving.Rijk.Omgevingswet.H05.BevoegdGezag
import Wetgeving.Rijk.Omgevingswet.H05.Vergunning
import Wetgeving.Rijk.Omgevingswet.H10.Gedoogplichten
import Wetgeving.Rijk.Omgevingswet.H13.Eindafrekening
import Wetgeving.Rijk.Omgevingswet.H16.VoorbereidingOmgevingsplan
import Wetgeving.Rijk.Omgevingswet.H22.Overgangsrecht

/-! # Omgevingswet -/

namespace Wetgeving.Omgevingswet

def regeling : Regelingsgegevens where
  naam := "Omgevingswet"
  soort := .wet
  id := some "BWBR0037885"
  toestand := some "2026-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0037885/2026-07-01"

end Wetgeving.Omgevingswet
