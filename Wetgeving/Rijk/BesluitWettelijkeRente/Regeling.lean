import Basis.Regeling
import Wetgeving.Rijk.BesluitWettelijkeRente.H01.Rente

/-! # Besluit vaststelling wettelijke rente -/

namespace Wetgeving.BesluitWettelijkeRente

def regeling : Regelingsgegevens where
  naam := "Besluit vaststelling wettelijke rente"
  soort := .amvb
  id := some "BWBR0047640"
  toestand := some "2027-01-01"
  staatsblad := [{ jaar := 2022, nummer := "520", link := some "https://zoek.officielebekendmakingen.nl/stb-2022-520.html" }]

end Wetgeving.BesluitWettelijkeRente
