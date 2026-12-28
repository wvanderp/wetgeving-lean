import Basis.Regeling
import Bekendmakingen.Staatsblad.NaamswijzigingWaterstaat1945.H01.Besluit

/-! # Besluit naamswijziging Departement van Waterstaat in 1945 -/

namespace Bekendmakingen.NaamswijzigingWaterstaat1945

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit naamswijziging Departement van Waterstaat in 1945"
  soort := .besluit
  id := some "stb-1945-F66"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001272002:00181"

end Bekendmakingen.NaamswijzigingWaterstaat1945
