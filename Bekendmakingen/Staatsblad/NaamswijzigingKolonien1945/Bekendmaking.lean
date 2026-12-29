import Basis.Regeling
import Bekendmakingen.Staatsblad.NaamswijzigingKolonien1945.H01.Besluit

/-! # Besluit naamswijziging Departement van Koloniën -/

namespace Bekendmakingen.NaamswijzigingKolonien1945

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit naamswijziging Departement van Koloniën"
  soort := .besluit
  id := some "stb-1945-F12"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000182631:mpeg21:a0004"

end Bekendmakingen.NaamswijzigingKolonien1945
