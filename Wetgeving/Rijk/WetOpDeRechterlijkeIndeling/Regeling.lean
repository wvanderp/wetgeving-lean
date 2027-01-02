import Basis.Regeling
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Arrondissementen
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Gerechten
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.Samenhang.Herindeling

/-! # Wet op de rechterlijke indeling -/

namespace Wetgeving.WetOpDeRechterlijkeIndeling

def regeling : Regelingsgegevens where
  naam := "Wet op de rechterlijke indeling"
  soort := .wet
  id := some "BWBR0002080"
  toestand := some "2027-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0002080/2027-01-01"
  staatsblad := [{ jaar := 1951, nummer := "347", link := some "https://zoek.officielebekendmakingen.nl/stb-1951-347.html" }]

end Wetgeving.WetOpDeRechterlijkeIndeling
