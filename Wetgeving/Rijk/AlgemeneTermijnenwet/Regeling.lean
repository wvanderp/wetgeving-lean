import Basis.Regeling
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Termijnen

/-! # Algemene termijnenwet -/

namespace Wetgeving.AlgemeneTermijnenwet

def regeling : Regelingsgegevens where
  naam := "Algemene termijnenwet"
  soort := .wet
  id := some "BWBR0002448"
  toestand := some "2010-10-10"
  bron := some "https://wetten.overheid.nl/BWBR0002448/2024-02-09"
  staatsblad := [{ jaar := 1964, nummer := "314", link := some "https://zoek.officielebekendmakingen.nl/stb-1964-314.html" }]

end Wetgeving.AlgemeneTermijnenwet
