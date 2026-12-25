import Basis.Regeling

/-! # Gaswet -/

namespace Wetgeving.Gaswet

def regeling : Regelingsgegevens where
  naam := "Gaswet"
  soort := .wet
  id := some "BWBR0011440"
  toestand := some "2024-01-01"
  vervallen := some "2026-01-01"

end Wetgeving.Gaswet
