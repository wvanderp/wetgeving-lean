import Basis.Regeling

/-! # Advocatenwet -/

namespace Wetgeving.Advocatenwet

def regeling : Regelingsgegevens where
  naam := "Advocatenwet"
  soort := .wet
  id := some "BWBR0002093"
  toestand := some "2026-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0002093/2026-01-01"
  staatsblad := [{ jaar := 1952, nummer := "365", link := some "https://zoek.officielebekendmakingen.nl/stb-1952-365.html" }]

end Wetgeving.Advocatenwet
