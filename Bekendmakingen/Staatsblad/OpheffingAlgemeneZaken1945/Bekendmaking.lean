import Basis.Regeling
import Bekendmakingen.Staatsblad.OpheffingAlgemeneZaken1945.H01.Besluit

/-! # Besluit opheffing Departement van Algemeene Zaken -/

namespace Bekendmakingen.OpheffingAlgemeneZaken1945

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit opheffing Departement van Algemeene Zaken"
  soort := .besluit
  id := some "stb-1945-f11"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000182631:mpeg21:a0004"

end Bekendmakingen.OpheffingAlgemeneZaken1945
