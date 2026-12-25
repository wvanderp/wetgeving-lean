import Basis.Regeling

/-! # Pensioenwet -/

namespace Wetgeving.Pensioenwet

def regeling : Regelingsgegevens where
  naam := "Pensioenwet"
  soort := .wet
  id := some "BWBR0020809"
  toestand := some "2026-01-01"

end Wetgeving.Pensioenwet
