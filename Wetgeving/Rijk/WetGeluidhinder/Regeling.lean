import Basis.Regeling
import Wetgeving.Rijk.WetGeluidhinder.H01.Begrippen

/-! # Wet geluidhinder -/

namespace Wetgeving.WetGeluidhinder

def regeling : Regelingsgegevens where
  naam := "Wet geluidhinder"
  soort := .wet
  id := some "BWBR0003227"
  vervallen := some "2024-01-01"
  toestand := some "2017-05-01"
  bron := some "https://wetten.overheid.nl/BWBR0003227/2023-12-31"
  staatsblad := [{ jaar := 1979, nummer := "99", link := some "https://zoek.officielebekendmakingen.nl/stb-1979-99.html" }]

end Wetgeving.WetGeluidhinder
