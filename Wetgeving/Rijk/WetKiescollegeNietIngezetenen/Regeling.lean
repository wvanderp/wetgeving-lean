import Basis.Regeling

/-! # Wet kiescollege niet-ingezetenen -/

namespace Wetgeving.WetKiescollegeNietIngezetenen

def regeling : Regelingsgegevens where
  naam := "Wet kiescollege niet-ingezetenen"
  soort := .wet
  id := some "BWBR0047384"
  toestand := some "2023-01-01"
  staatsblad := [{ jaar := 2022, nummer := "410", link := some "https://zoek.officielebekendmakingen.nl/stb-2022-410.html" }]

end Wetgeving.WetKiescollegeNietIngezetenen
