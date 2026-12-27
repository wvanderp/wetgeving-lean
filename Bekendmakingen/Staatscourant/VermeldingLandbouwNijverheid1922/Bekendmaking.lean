import Basis.Regeling
import Bekendmakingen.Staatscourant.VermeldingLandbouwNijverheid1922.H01.Besluit

/-! # Vermelding van de opheffing van Landbouw, Nijverheid en Handel in 1922 -/

namespace Bekendmakingen.VermeldingLandbouwNijverheid1922

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van de opheffing van Landbouw, Nijverheid en Handel in 1922"
  soort := .besluit
  id := some "stb-1922-606"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000168268:mpeg21:a0002"

end Bekendmakingen.VermeldingLandbouwNijverheid1922
