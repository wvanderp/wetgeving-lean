import Basis.Regeling
import Bekendmakingen.Staatsblad.VermeldingPosterijen1948.H01.Besluit

/-! # Vermelding van het besluit over de posterijen van 1948 -/

namespace Bekendmakingen.VermeldingPosterijen1948

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van het besluit over de posterijen van 1948"
  soort := .besluit
  id := some "stb-I-76"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000167386:mpeg21:a0001"

end Bekendmakingen.VermeldingPosterijen1948
