import Basis.Regeling

/-! # Wet op de Europese ondernemingsraden -/

namespace Wetgeving.WetOpDeEuropeseOndernemingsraden

def regeling : Regelingsgegevens where
  naam := "Wet op de Europese ondernemingsraden"
  soort := .wet
  id := some "BWBR0008508"
  toestand := some "2017-12-16"
  staatsblad := [{ jaar := 1997, nummer := "32", link := some "https://zoek.officielebekendmakingen.nl/stb-1997-32.html" }]

end Wetgeving.WetOpDeEuropeseOndernemingsraden
