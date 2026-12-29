import Basis.Regeling

/-! # Ambtenarenwet 2017 -/

namespace Wetgeving.Ambtenarenwet2017

def regeling : Regelingsgegevens where
  naam := "Ambtenarenwet 2017"
  soort := .wet
  id := some "BWBR0001947"
  toestand := some "2025-07-01"
  bron := some "https://wetten.overheid.nl/BWBR0001947/2025-07-01"
  staatsblad := [{ jaar := 1929, nummer := "530", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001206001:00377" }]

end Wetgeving.Ambtenarenwet2017
