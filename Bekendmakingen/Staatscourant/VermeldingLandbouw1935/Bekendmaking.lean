import Basis.Regeling
import Bekendmakingen.Staatscourant.VermeldingLandbouw1935.H01.Besluit

/-! # Vermelding van de instelling van Landbouw en Visserij in 1935 -/

namespace Bekendmakingen.VermeldingLandbouw1935

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van de instelling van Landbouw en Visserij in 1935"
  soort := .besluit
  id := some "stcrt-1935-10-29"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000163693:mpeg21:a0002"

end Bekendmakingen.VermeldingLandbouw1935
