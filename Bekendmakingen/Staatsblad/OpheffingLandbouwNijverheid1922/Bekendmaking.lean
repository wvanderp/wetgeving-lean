import Basis.Regeling
import Bekendmakingen.Staatsblad.OpheffingLandbouwNijverheid1922.H01.Besluit

/-! # Besluit opheffing Ministerie van Landbouw, Nijverheid en Handel -/

namespace Bekendmakingen.OpheffingLandbouwNijverheid1922

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit opheffing Ministerie van Landbouw, Nijverheid en Handel"
  soort := .besluit
  id := some "stb-1922-606"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001179002:00149"

end Bekendmakingen.OpheffingLandbouwNijverheid1922
