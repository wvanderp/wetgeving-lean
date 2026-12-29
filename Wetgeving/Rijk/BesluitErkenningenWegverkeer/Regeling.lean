import Basis.Regeling
import Wetgeving.Rijk.BesluitErkenningenWegverkeer.H01.Erkenningen

/-! # Besluit erkenningen wegverkeer -/

namespace Wetgeving.BesluitErkenningenWegverkeer

def regeling : Regelingsgegevens where
  naam := "Besluit erkenningen wegverkeer"
  soort := .amvb
  id := some "BWBR0051671"
  toestand := some "2026-07-04"
  bron := some "https://wetten.overheid.nl/BWBR0051671/2026-07-04"
  staatsblad := [{ jaar := 2025, nummer := "309", link := some "https://zoek.officielebekendmakingen.nl/stb-2025-309.html" }]

end Wetgeving.BesluitErkenningenWegverkeer
