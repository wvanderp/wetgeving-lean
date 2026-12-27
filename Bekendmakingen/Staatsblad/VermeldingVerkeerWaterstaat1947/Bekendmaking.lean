import Basis.Regeling
import Bekendmakingen.Staatsblad.VermeldingVerkeerWaterstaat1947.H01.Besluit

/-! # Vermelding van het besluit over Verkeer en Waterstaat van 1947 -/

namespace Bekendmakingen.VermeldingVerkeerWaterstaat1947

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van het besluit over Verkeer en Waterstaat van 1947"
  soort := .besluit
  id := some "stb-H-63"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000165015:mpeg21:a0003"

end Bekendmakingen.VermeldingVerkeerWaterstaat1947
