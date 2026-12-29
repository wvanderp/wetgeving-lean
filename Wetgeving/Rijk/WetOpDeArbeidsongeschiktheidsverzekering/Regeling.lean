import Basis.Regeling

/-! # Wet op de arbeidsongeschiktheidsverzekering -/

namespace Wetgeving.WetOpDeArbeidsongeschiktheidsverzekering

def regeling : Regelingsgegevens where
  naam := "Wet op de arbeidsongeschiktheidsverzekering"
  soort := .wet
  id := some "BWBR0002524"
  toestand := some "2026-10-08"
  staatsblad := [{ jaar := 1966, nummer := "84", link := some "https://zoek.officielebekendmakingen.nl/stb-1966-84.html" }]

end Wetgeving.WetOpDeArbeidsongeschiktheidsverzekering
