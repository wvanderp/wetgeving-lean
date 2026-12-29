import Basis.Regeling
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H02.Zorgplicht
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H03.MilieubelastendeActiviteiten
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H06.Rijkswateren
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H08.Rijkswegen
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H11.Houtopstanden
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H18.Personenmobiliteit

/-! # Besluit activiteiten leefomgeving -/

namespace Wetgeving.BesluitActiviteitenLeefomgeving

def regeling : Regelingsgegevens where
  naam := "Besluit activiteiten leefomgeving"
  soort := .amvb
  id := some "BWBR0041330"
  toestand := some "2026-12-18"
  bron := some "https://wetten.overheid.nl/BWBR0041330/2026-12-18"
  staatsblad := [{ jaar := 2018, nummer := "293", link := some "https://zoek.officielebekendmakingen.nl/stb-2018-293.html" }]

end Wetgeving.BesluitActiviteitenLeefomgeving
