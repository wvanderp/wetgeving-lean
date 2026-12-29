import Basis.Regeling
import Bekendmakingen.Staatsblad.NaamswijzigingOpenbareWerken1945.H01.Besluit

/-! # Besluit naamswijziging Ministerie van Openbare Werken -/

namespace Bekendmakingen.NaamswijzigingOpenbareWerken1945

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit naamswijziging Ministerie van Openbare Werken"
  soort := .besluit
  id := some "stb-1945-F151"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001272003:00093"

end Bekendmakingen.NaamswijzigingOpenbareWerken1945
