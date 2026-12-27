import Basis.Regeling
import Bekendmakingen.Staatsblad.VermeldingWaterstaat1945.H01.Besluit

/-! # Vermelding van het besluit over de naam van Waterstaat van 1945 -/

namespace Bekendmakingen.VermeldingWaterstaat1945

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van het besluit over de naam van Waterstaat van 1945"
  soort := .besluit
  id := some "stb-F-66"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000182282:mpeg21:a0003"

end Bekendmakingen.VermeldingWaterstaat1945
