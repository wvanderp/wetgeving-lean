import Basis.Regeling

/-! # Faillissementswet -/

namespace Wetgeving.Faillissementswet

def regeling : Regelingsgegevens where
  naam := "Faillissementswet"
  soort := .wet
  id := some "BWBR0001860"
  toestand := some "2026-09-01"
  staatsblad := [{ jaar := 1893, nummer := "140", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001101002:00185" }]

end Wetgeving.Faillissementswet
