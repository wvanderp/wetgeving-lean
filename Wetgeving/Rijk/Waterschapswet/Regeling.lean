import Basis.Regeling
import Wetgeving.Rijk.Waterschapswet.H01.Waterschap
import Wetgeving.Rijk.Waterschapswet.H02.Reglement
import Wetgeving.Rijk.Waterschapswet.H04.DigitaalVergaderen
import Wetgeving.Rijk.Waterschapswet.H04.Lidmaatschap
import Wetgeving.Rijk.Waterschapswet.H04.Samenstelling
import Wetgeving.Rijk.Waterschapswet.H04.Vereisten
import Wetgeving.Rijk.Waterschapswet.H04.Vergadering
import Wetgeving.Rijk.Waterschapswet.H04.Vergoeding
import Wetgeving.Rijk.Waterschapswet.H05.DagelijksBestuur
import Wetgeving.Rijk.Waterschapswet.H06.Voorzitter
import Wetgeving.Rijk.Waterschapswet.H06a.Ombudsman
import Wetgeving.Rijk.Waterschapswet.H06a.Rekenkamer
import Wetgeving.Rijk.Waterschapswet.H08.Secretaris
import Wetgeving.Rijk.Waterschapswet.H08a.Geheimhouding
import Wetgeving.Rijk.Waterschapswet.Samenhang.Bestuur
import Wetgeving.Rijk.Waterschapswet.Samenhang.Grondwet

/-! # Waterschapswet -/

namespace Wetgeving.Waterschapswet

def regeling : Regelingsgegevens where
  naam := "Waterschapswet"
  soort := .wet
  id := some "BWBR0005108"
  toestand := some "2026-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0005108/2026-01-01"

end Wetgeving.Waterschapswet
