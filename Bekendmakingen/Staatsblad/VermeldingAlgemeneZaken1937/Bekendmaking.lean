import Basis.Regeling
import Bekendmakingen.Staatsblad.VermeldingAlgemeneZaken1937.H01.Besluit

/-! # Vermelding van het besluit tot instelling van het Ministerie van Algemene Zaken van 1937 -/

namespace Bekendmakingen.VermeldingAlgemeneZaken1937

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Vermelding van het besluit tot instelling van het Ministerie van Algemene Zaken van 1937"
  soort := .besluit
  id := some "stb-1937-140"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB08:000182184:mpeg21:a0002"

end Bekendmakingen.VermeldingAlgemeneZaken1937
