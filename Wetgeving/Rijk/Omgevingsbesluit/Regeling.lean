import Basis.Regeling
import Wetgeving.Rijk.Omgevingsbesluit.H02.GemeentelijkeRegels
import Wetgeving.Rijk.Omgevingsbesluit.H04.BevoegdGezag

/-! # Omgevingsbesluit -/

namespace Wetgeving.Omgevingsbesluit

def regeling : Regelingsgegevens where
  naam := "Omgevingsbesluit"
  soort := .amvb
  id := some "BWBR0041278"
  toestand := some "2027-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0041278/2027-01-01"
  staatsblad := [{ jaar := 2018, nummer := "290", link := some "https://zoek.officielebekendmakingen.nl/stb-2018-290.html" }]

end Wetgeving.Omgevingsbesluit
