import Basis.Regeling
import Bekendmakingen.Staatsblad.VermeldingEconomischeZaken1937.H01.Besluit

/-! # Vermelding van het besluit over Economische Zaken van 1937 -/

namespace Bekendmakingen.VermeldingEconomischeZaken1937

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van het besluit over Economische Zaken van 1937"
  soort := .besluit
  id := some "stb-1937-141"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000182195:mpeg21:a0002"

end Bekendmakingen.VermeldingEconomischeZaken1937
