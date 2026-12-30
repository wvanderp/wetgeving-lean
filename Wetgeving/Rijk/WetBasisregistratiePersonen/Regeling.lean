import Basis.Regeling
import Wetgeving.Rijk.WetBasisregistratiePersonen.H01.Algemeen
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Burger
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Inschrijving
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Mededelingen
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.NietIngezetenen
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.OpenbareLichamen
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Samenhang
import Wetgeving.Rijk.WetBasisregistratiePersonen.H03.Verstrekking
import Wetgeving.Rijk.WetBasisregistratiePersonen.H04.Slotbepalingen
import Wetgeving.Rijk.WetBasisregistratiePersonen.H04.Toezicht

/-! # Wet basisregistratie personen -/

namespace Wetgeving.WetBasisregistratiePersonen

def regeling : Regelingsgegevens where
  naam := "Wet basisregistratie personen"
  soort := .wet
  id := some "BWBR0033715"
  toestand := some "2026-10-01"
  bron := some "https://wetten.overheid.nl/BWBR0033715/2026-10-01"
  staatsblad := [{ jaar := 2013, nummer := "315", link := some "https://zoek.officielebekendmakingen.nl/stb-2013-315.html" }]

end Wetgeving.WetBasisregistratiePersonen
