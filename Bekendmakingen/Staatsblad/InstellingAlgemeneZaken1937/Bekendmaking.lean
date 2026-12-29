import Basis.Regeling
import Bekendmakingen.Staatsblad.InstellingAlgemeneZaken1937.H01.Besluit

/-! # Besluit instelling Ministerie van Algemene Zaken in 1937 -/

namespace Bekendmakingen.InstellingAlgemeneZaken1937

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit instelling Ministerie van Algemene Zaken in 1937"
  soort := .besluit
  id := some "stb-1937-140"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001253002:00009"

end Bekendmakingen.InstellingAlgemeneZaken1937
