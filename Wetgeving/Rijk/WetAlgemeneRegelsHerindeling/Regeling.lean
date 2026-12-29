import Basis.Regeling
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H01.Begrippen
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H02.Bevoegdheid
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H02.Voorbereiding
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H02.Zienswijzen
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H04.Toezicht
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H05.Samenwerking
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H05.Voorschriften
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H06.Rechtsopvolging
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H07.Verkiezing
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H07.Zittingsduur
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H08.Personeel
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.Samenhang.Gemeentewet
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.Samenhang.Grondwet
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.Scenarios.TweeGemeentenGaanSamen

/-! # Wet algemene regels herindeling -/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

def regeling : Regelingsgegevens where
  naam := "Wet algemene regels herindeling"
  soort := .wet
  id := some "BWBR0003718"
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0003718/2024-01-01"
  staatsblad := [{ jaar := 1984, nummer := "475", link := some "https://zoek.officielebekendmakingen.nl/stb-1984-475.html" }]

end Wetgeving.WetAlgemeneRegelsHerindeling
