import Basis.Regeling
import Bekendmakingen.Staatsblad.InstellingLandbouw1940.H01.Besluit

/-! # Besluit instelling Ministerie van Landbouw en Visserij in 1940 -/

namespace Bekendmakingen.InstellingLandbouw1940

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit instelling Ministerie van Landbouw en Visserij in 1940"
  soort := .besluit
  id := some "stb-1940-140"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001265002:00263"

end Bekendmakingen.InstellingLandbouw1940
