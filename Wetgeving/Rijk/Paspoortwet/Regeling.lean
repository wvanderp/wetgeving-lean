import Basis.Regeling
import Wetgeving.Rijk.Paspoortwet.Verwijzingen

/-! # Paspoortwet -/

namespace Wetgeving.Paspoortwet

def regeling : Regelingsgegevens where
  naam := "Paspoortwet"
  soort := .wet
  id := some "BWBR0005212"
  toestand := some "2026-10-01"
  bron := some "https://wetten.overheid.nl/BWBR0005212/2026-10-01"
  staatsblad := [{ jaar := 1991, nummer := "498", link := some "https://zoek.officielebekendmakingen.nl/stb-1991-498.html" }]

end Wetgeving.Paspoortwet
