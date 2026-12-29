import Basis.Regeling
import Wetgeving.Rijk.WetLuchtvaart.H01.Luchtvaartuig
import Wetgeving.Rijk.WetLuchtvaart.H08a.Gegevens
import Wetgeving.Rijk.WetLuchtvaart.Samenhang.WetOpenOverheid

/-! # Wet luchtvaart -/

namespace Wetgeving.WetLuchtvaart

def regeling : Regelingsgegevens where
  naam := "Wet luchtvaart"
  soort := .wet
  id := some "BWBR0005555"
  toestand := some "2026-11-01"
  bron := some "https://wetten.overheid.nl/BWBR0005555/2026-11-01"
  staatsblad := [{ jaar := 1992, nummer := "368", link := some "https://zoek.officielebekendmakingen.nl/stb-1992-368.html" }]

end Wetgeving.WetLuchtvaart
