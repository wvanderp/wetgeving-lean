import Basis.Regeling
import Wetgeving.Rijk.BesluitGeluidhinder.H01.Begrippen

/-! # Besluit geluidhinder -/

namespace Wetgeving.BesluitGeluidhinder

def regeling : Regelingsgegevens where
  naam := "Besluit geluidhinder"
  soort := .amvb
  id := some "BWBR0020445"
  vervallen := some "2024-01-01"
  toestand := some "2022-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0020445/2023-12-31"
  staatsblad := [{ jaar := 2006, nummer := "532", link := some "https://zoek.officielebekendmakingen.nl/stb-2006-532.html" }]

end Wetgeving.BesluitGeluidhinder
