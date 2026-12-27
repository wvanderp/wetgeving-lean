import Basis.Regeling
import Bekendmakingen.Staatsblad.InstellingLandbouw1905.H01.Besluit

/-! # Besluit instelling Ministerie van Landbouw, Nijverheid en Handel -/

namespace Bekendmakingen.InstellingLandbouw1905

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit instelling Ministerie van Landbouw, Nijverheid en Handel"
  soort := .besluit
  id := some "stb-1905-264"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000176386:mpeg21:a0002"

end Bekendmakingen.InstellingLandbouw1905
