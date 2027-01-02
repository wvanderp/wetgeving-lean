import Basis.Regeling
import Wetgeving.Rijk.BesluitServicekosten.Bijlage

/-! # Besluit servicekosten -/

namespace Wetgeving.BesluitServicekosten

def regeling : Regelingsgegevens where
  naam := "Besluit servicekosten"
  soort := .amvb
  id := some "BWBR0014932"
  toestand := some "2027-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0014932/2027-01-01"
  staatsblad := [{ jaar := 2003, nummer := "170", link := some "https://zoek.officielebekendmakingen.nl/stb-2003-170.html" }]

end Wetgeving.BesluitServicekosten
