import Basis.Regeling
import Bekendmakingen.Staatsblad.InstellingOpenbareWerken1945.H01.Besluit

/-! # Besluit instelling, wijziging en opheffing van ministeries in juni 1945 -/

namespace Bekendmakingen.InstellingOpenbareWerken1945

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit instelling, wijziging en opheffing van ministeries in juni 1945"
  soort := .besluit
  id := some "stb-1945-F113"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001272002:00359"

end Bekendmakingen.InstellingOpenbareWerken1945
