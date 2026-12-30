import Basis.Regeling

/-! # Auteurswet -/

namespace Wetgeving.Auteurswet

def regeling : Regelingsgegevens where
  naam := "Auteurswet"
  soort := .wet
  id := some "BWBR0001886"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 1912, nummer := "308", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001144002:00191" }]

end Wetgeving.Auteurswet
