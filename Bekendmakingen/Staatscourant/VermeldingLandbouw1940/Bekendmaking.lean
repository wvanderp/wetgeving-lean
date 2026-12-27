import Basis.Regeling
import Bekendmakingen.Staatscourant.VermeldingLandbouw1940.H01.Besluit

/-! # Vermelding van de instelling van Landbouw en Visserij in 1940 -/

namespace Bekendmakingen.VermeldingLandbouw1940

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van de instelling van Landbouw en Visserij in 1940"
  soort := .besluit
  id := some "stcrt-1940-05-08"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000168009:mpeg21:a0002"

end Bekendmakingen.VermeldingLandbouw1940
