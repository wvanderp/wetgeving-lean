import Basis.Regeling
import Bekendmakingen.Staatsblad.OpheffingScheepvaart1946.H01.Besluit

/-! # Besluit opheffing en taakverdeling van ministeries in 1946 -/

namespace Bekendmakingen.OpheffingScheepvaart1946

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit opheffing en taakverdeling van ministeries in 1946"
  soort := .besluit
  id := some "stb-1946-G186"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001273003:00211"

end Bekendmakingen.OpheffingScheepvaart1946
