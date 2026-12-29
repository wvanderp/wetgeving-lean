import Basis.Regeling
import Wetgeving.Rijk.Wegenwet.H02.Openbaarheid
import Wetgeving.Rijk.Wegenwet.H04.Onderhoud

/-! # Wegenwet -/

namespace Wetgeving.Wegenwet

def regeling : Regelingsgegevens where
  naam := "Wegenwet"
  soort := .wet
  id := some "BWBR0001948"
  toestand := some "2024-01-01"
  bron := some "https://wetten.overheid.nl/BWBR0001948/2024-02-09"
  staatsblad := [{ jaar := 1930, nummer := "342", link := some "https://resolver.kb.nl/resolve?urn=MMKB10:001217002:00205" }]

end Wetgeving.Wegenwet
