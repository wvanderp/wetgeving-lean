import Basis.Regeling
import Wetgeving.Rijk.WetTijdelijkHuisverbod.H01.Huisverbod
import Wetgeving.Rijk.WetTijdelijkHuisverbod.Samenhang.AlgemeneTermijnenwet
import Wetgeving.Rijk.WetTijdelijkHuisverbod.Samenhang.WetboekVanStrafvordering
import Wetgeving.Rijk.WetTijdelijkHuisverbod.Verwijzingen

/-! # Wet tijdelijk huisverbod -/

namespace Wetgeving.WetTijdelijkHuisverbod

def regeling : Regelingsgegevens where
  naam := "Wet tijdelijk huisverbod"
  soort := .wet
  id := some "BWBR0024649"
  toestand := some "2020-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0024649/2024-02-09"
  staatsblad := [{ jaar := 2008, nummer := "421", link := some "https://zoek.officielebekendmakingen.nl/stb-2008-421.html" }]

end Wetgeving.WetTijdelijkHuisverbod
