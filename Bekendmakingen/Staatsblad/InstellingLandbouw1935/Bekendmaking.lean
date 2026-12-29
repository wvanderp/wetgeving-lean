import Basis.Regeling
import Bekendmakingen.Staatsblad.InstellingLandbouw1935.H01.Besluit

/-! # Besluit instelling Ministerie van Landbouw en Visserij in 1935 -/

namespace Bekendmakingen.InstellingLandbouw1935

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit instelling Ministerie van Landbouw en Visserij in 1935"
  soort := .besluit
  id := some "stb-1935-517"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001244004:00303"

end Bekendmakingen.InstellingLandbouw1935
