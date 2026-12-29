import Basis.Regeling
import Wetgeving.Rijk.Postwet2009.H01.Begrippen
import Wetgeving.Rijk.Postwet2009.H01.Stukken
import Wetgeving.Rijk.Postwet2009.H02.Briefgeheim
import Wetgeving.Rijk.Postwet2009.H04.Tarieven
import Wetgeving.Rijk.Postwet2009.H04.Uitvoering
import Wetgeving.Rijk.Postwet2009.H04.UniverselePostdienst
import Wetgeving.Rijk.Postwet2009.H06.Postzegels
import Wetgeving.Rijk.Postwet2009.H14.Overgangsrecht
import Wetgeving.Rijk.Postwet2009.Scenarios.DecemberzegelsVanVorigJaar

/-! # Postwet 2009 -/

namespace Wetgeving.Postwet2009

def regeling : Regelingsgegevens where
  naam := "Postwet 2009"
  soort := .wet
  id := some "BWBR0025572"
  toestand := some "2019-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0025572/2019-01-01"
  staatsblad := [{ jaar := 2009, nummer := "155", link := some "https://zoek.officielebekendmakingen.nl/stb-2009-155.html" }]

end Wetgeving.Postwet2009
