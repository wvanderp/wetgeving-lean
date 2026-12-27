import Basis.Regeling
import Bekendmakingen.Staatscourant.VermeldingEconomieArbeid1931.H01.Besluit

/-! # Vermelding van de instelling van Economische Zaken en Arbeid in 1931 -/

namespace Bekendmakingen.VermeldingEconomieArbeid1931

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van de instelling van Economische Zaken en Arbeid in 1931"
  soort := .besluit
  id := some "stb-1931-501"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000163348:mpeg21:a0002"

end Bekendmakingen.VermeldingEconomieArbeid1931
