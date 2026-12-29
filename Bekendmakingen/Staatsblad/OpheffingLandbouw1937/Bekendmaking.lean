import Basis.Regeling
import Bekendmakingen.Staatsblad.OpheffingLandbouw1937.H01.Besluit

/-! # Besluit opheffing Ministerie van Landbouw en Visserij in 1937 -/

namespace Bekendmakingen.OpheffingLandbouw1937

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit opheffing Ministerie van Landbouw en Visserij in 1937"
  soort := .besluit
  id := some "stb-1937-141"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001253002:00011"

end Bekendmakingen.OpheffingLandbouw1937
