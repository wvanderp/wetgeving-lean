import Basis.Regeling
import Wetgeving.Rijk.WetOpDeKansspelbelasting.H01.Belastingplicht
import Wetgeving.Rijk.WetOpDeKansspelbelasting.H02.Prijs
import Wetgeving.Rijk.WetOpDeKansspelbelasting.H04.Tarief
import Wetgeving.Rijk.WetOpDeKansspelbelasting.H05.Heffing
import Wetgeving.Rijk.WetOpDeKansspelbelasting.Samenhang.WetOpDeKansspelen

/-! # Wet op de kansspelbelasting -/

namespace Wetgeving.WetOpDeKansspelbelasting

def regeling : Regelingsgegevens where
  naam := "Wet op de kansspelbelasting"
  soort := .wet
  id := some "BWBR0002359"
  toestand := some "2026-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0002359/2026-01-01"
  staatsblad := [{ jaar := 1961, nummer := "313", link := some "https://zoek.officielebekendmakingen.nl/stb-1961-313.html" }]

end Wetgeving.WetOpDeKansspelbelasting
