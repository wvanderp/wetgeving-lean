import Basis.Regeling
import Bekendmakingen.Staatsblad.IntrekkingDefensie1914.H01.Besluit

/-! # Besluit intrekking instelling Departement van Defensie -/

namespace Bekendmakingen.IntrekkingDefensie1914

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit intrekking instelling Departement van Defensie"
  soort := .besluit
  id := some "stb-1914-363"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000177160:mpeg21:a0001"

end Bekendmakingen.IntrekkingDefensie1914
