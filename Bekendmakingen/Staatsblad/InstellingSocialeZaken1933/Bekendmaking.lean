import Basis.Regeling
import Bekendmakingen.Staatsblad.InstellingSocialeZaken1933.H01.Besluit

/-! # Besluit instelling Ministerie van Sociale Zaken -/

namespace Bekendmakingen.InstellingSocialeZaken1933

open Wetgeving

def bekendmaking : Regelingsgegevens where
  naam := "Besluit instelling Ministerie van Sociale Zaken"
  soort := .besluit
  id := some "stb-1933-311"
  bron := some "https://resolver.kb.nl/resolve?urn=MMKB10:001233002:00424"

end Bekendmakingen.InstellingSocialeZaken1933
