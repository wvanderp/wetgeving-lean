import Basis.Regeling
import Wetgeving.Rijk.BesluitOmgevingsrecht.H02.Inrichting
import Wetgeving.Rijk.BesluitOmgevingsrecht.H02.Vergunningplicht

/-! # Besluit omgevingsrecht -/

namespace Wetgeving.BesluitOmgevingsrecht

def regeling : Regelingsgegevens where
  naam := "Besluit omgevingsrecht"
  soort := .amvb
  id := some "BWBR0027464"
  vervallen := some "2024-01-01"
  toestand := some "2023-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0027464/2023-12-31"
  staatsblad := [{ jaar := 2010, nummer := "143", link := some "https://zoek.officielebekendmakingen.nl/stb-2010-143.html" }]

end Wetgeving.BesluitOmgevingsrecht
