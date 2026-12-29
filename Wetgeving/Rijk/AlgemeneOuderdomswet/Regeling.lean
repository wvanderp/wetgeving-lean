import Basis.Regeling

/-! # Algemene Ouderdomswet -/

namespace Wetgeving.AlgemeneOuderdomswet

def regeling : Regelingsgegevens where
  naam := "Algemene Ouderdomswet"
  soort := .wet
  id := some "BWBR0002221"
  toestand := some "2026-07-01"
  staatsblad := [{ jaar := 1956, nummer := "281" }]

end Wetgeving.AlgemeneOuderdomswet
