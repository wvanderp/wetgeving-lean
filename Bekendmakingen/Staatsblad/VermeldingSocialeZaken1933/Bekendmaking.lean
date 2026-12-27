import Basis.Regeling
import Bekendmakingen.Staatsblad.VermeldingSocialeZaken1933.H01.Besluit

/-! # Vermelding van de instelling van Sociale Zaken in 1933 -/

namespace Bekendmakingen.VermeldingSocialeZaken1933

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van de instelling van Sociale Zaken in 1933"
  soort := .besluit
  id := some "stb-1933-311"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000181329:mpeg21:a0002"

end Bekendmakingen.VermeldingSocialeZaken1933
