import Basis.Regeling
import Bekendmakingen.Staatsblad.VermeldingOpenbareWerken1945.H01.Besluit

/-! # Vermelding van het besluit over de naam van Openbare Werken van 1945 -/

namespace Bekendmakingen.VermeldingOpenbareWerken1945

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van het besluit over de naam van Openbare Werken van 1945"
  soort := .besluit
  id := some "stb-F-151"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000182344:mpeg21:a0002"

end Bekendmakingen.VermeldingOpenbareWerken1945
