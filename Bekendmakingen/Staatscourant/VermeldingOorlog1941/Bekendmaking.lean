import Basis.Regeling
import Bekendmakingen.Staatscourant.VermeldingOorlog1941.H01.Besluit

/-! # Vermelding van de instelling van het Departement van Oorlog in 1941 -/

namespace Bekendmakingen.VermeldingOorlog1941

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van de instelling van het Departement van Oorlog in 1941"
  soort := .besluit
  id := some "stcrt-1945-11-21-oorlog"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000182441:mpeg21:a0003"

end Bekendmakingen.VermeldingOorlog1941
