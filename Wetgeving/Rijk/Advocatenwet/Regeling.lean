import Basis.Regeling

/-! # Advocatenwet -/

namespace Wetgeving.Advocatenwet

def regeling : Regelingsgegevens where
  naam := "Advocatenwet"
  soort := .wet
  id := some "BWBR0002093"
  toestand := some "2020-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0002093/2024-02-09"

end Wetgeving.Advocatenwet
