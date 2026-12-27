import Basis.Regeling
import Bekendmakingen.Staatscourant.VermeldingMarineKolonien1840.H01.Besluit

/-! # Vermelding van de vereniging van Marine en Koloniën in 1840 -/

namespace Bekendmakingen.VermeldingMarineKolonien1840

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van de vereniging van Marine en Koloniën in 1840"
  soort := .besluit
  id := some "stcrt-1840-07-23-marine"
  bron := some "https://resolver.kb.nl/resolve?urn=ddd:010066478:mpeg21:a0001"

end Bekendmakingen.VermeldingMarineKolonien1840
