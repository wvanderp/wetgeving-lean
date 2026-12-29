import Basis.Regeling

/-! # Wet ambtenaren defensie -/

namespace Wetgeving.WetAmbtenarenDefensie

def regeling : Regelingsgegevens where
  naam := "Wet ambtenaren defensie"
  soort := .wet
  id := some "BWBR0001952"
  toestand := some "2026-01-01"
  staatsblad := [{ jaar := 1931, nummer := "519", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001224001:00405" }]

end Wetgeving.WetAmbtenarenDefensie
