import Basis.Regeling
import Wetgeving.Rijk.BesluitVoertuigen.H03.Keuringsplicht

/-! # Besluit voertuigen -/

namespace Wetgeving.BesluitVoertuigen

def regeling : Regelingsgegevens where
  naam := "Besluit voertuigen"
  soort := .amvb
  id := some "BWBR0025554"
  toestand := some "2026-07-04"
  bron := some "https://wetten.overheid.nl/BWBR0025554/2026-07-04"
  staatsblad := [{ jaar := 2009, nummer := "143", link := some "https://zoek.officielebekendmakingen.nl/stb-2009-143.html" }]

end Wetgeving.BesluitVoertuigen
