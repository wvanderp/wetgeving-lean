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
import Wetgeving.Rijk.Waterschapswet.H09.AlgemeneBepalingen
import Wetgeving.Rijk.Waterschapswet.H10.AlgemeenBestuur
import Wetgeving.Rijk.Waterschapswet.H11.DagelijksBestuurEnVoorzitter
import Wetgeving.Rijk.Waterschapswet.H12a.Rekenkameronderzoek
import Wetgeving.Rijk.Waterschapswet.H13.Kosten
import Wetgeving.Rijk.Waterschapswet.H14.Begroting
import Wetgeving.Rijk.Waterschapswet.H14.Jaarrekening
import Wetgeving.Rijk.Waterschapswet.H15.Controle
import Wetgeving.Rijk.Waterschapswet.H16.Belastingen
import Wetgeving.Rijk.Waterschapswet.H17.Kostentoedeling
import Wetgeving.Rijk.Waterschapswet.H17.Watersysteemheffing
import Wetgeving.Rijk.Waterschapswet.H17b.Zuiveringsheffing
import Wetgeving.Rijk.Waterschapswet.H18.Heffing
import Wetgeving.Rijk.Waterschapswet.H18.Invordering
import Wetgeving.Rijk.Waterschapswet.H21.Vernietiging
import Wetgeving.Rijk.Waterschapswet.Overgang.Evaluatie
import Wetgeving.Rijk.Waterschapswet.Samenhang.Bestuur
import Wetgeving.Rijk.Waterschapswet.Samenhang.Bevoegdheden
import Wetgeving.Rijk.Waterschapswet.Samenhang.Financien
import Wetgeving.Rijk.Waterschapswet.Samenhang.Grondwet
import Wetgeving.Rijk.Waterschapswet.Samenhang.Rechtsbescherming
import Wetgeving.Rijk.Waterschapswet.Samenhang.Waterwet
import Wetgeving.Rijk.Waterschapswet.Samenhang.WetOpenOverheid

/-! # Waterschapswet -/

namespace Wetgeving.Waterschapswet

def regeling : Regelingsgegevens where
  naam := "Waterschapswet"
  soort := .wet
  id := some "BWBR0005108"
  toestand := some "2026-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0005108/2026-01-01"
  staatsblad := [{ jaar := 1991, nummer := "379", link := some "https://zoek.officielebekendmakingen.nl/stb-1991-379.html" }]

end Wetgeving.Waterschapswet
