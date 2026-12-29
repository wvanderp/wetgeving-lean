import Basis.Regeling
import Wetgeving.Rijk.Mediawet2008.H02.Afwikkeling
import Wetgeving.Rijk.Mediawet2008.H02.Erkenning
import Wetgeving.Rijk.Mediawet2008.H02.Intrekking
import Wetgeving.Rijk.Mediawet2008.H07.Sancties
import Wetgeving.Rijk.Mediawet2008.Samenhang.AlgemeneWetBestuursrecht
import Wetgeving.Rijk.Mediawet2008.Samenhang.Grondwet
import Wetgeving.Rijk.Mediawet2008.Scenarios.OmroepUitHetBestel

/-! # Mediawet 2008 -/

namespace Wetgeving.Mediawet2008

def regeling : Regelingsgegevens where
  naam := "Mediawet 2008"
  soort := .wet
  id := some "BWBR0025028"
  toestand := some "2026-10-31"
  staatsblad := [{ jaar := 2008, nummer := "583", link := some "https://zoek.officielebekendmakingen.nl/stb-2008-583.html" }]

end Wetgeving.Mediawet2008
