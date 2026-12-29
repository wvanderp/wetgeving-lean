import Basis.Regeling
import Wetgeving.Rijk.Winkeltijdenwet.H01.Kalender
import Wetgeving.Rijk.Winkeltijdenwet.H01.Verboden
import Wetgeving.Rijk.Winkeltijdenwet.H01.Winkel
import Wetgeving.Rijk.Winkeltijdenwet.Samenhang.Gemeentewet

/-! # Winkeltijdenwet -/

namespace Wetgeving.Winkeltijdenwet

def regeling : Regelingsgegevens where
  naam := "Winkeltijdenwet"
  soort := .wet
  id := some "BWBR0007952"
  toestand := some "2022-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0007952/2024-02-09"
  staatsblad := [{ jaar := 1996, nummer := "182", link := some "https://zoek.officielebekendmakingen.nl/stb-1996-182.html" }]

end Wetgeving.Winkeltijdenwet
