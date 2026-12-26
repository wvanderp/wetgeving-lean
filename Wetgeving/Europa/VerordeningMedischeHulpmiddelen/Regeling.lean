import Basis.Regeling
import Wetgeving.Europa.VerordeningMedischeHulpmiddelen.H02.CEMarkering
import Wetgeving.Europa.VerordeningMedischeHulpmiddelen.H02.Leveringsonderbreking
import Wetgeving.Europa.VerordeningMedischeHulpmiddelen.H10.Overgang

/-! # Verordening (EU) 2017/745 betreffende medische hulpmiddelen -/

namespace Wetgeving.VerordeningMedischeHulpmiddelen

def regeling : Regelingsgegevens where
  naam := "Verordening (EU) 2017/745 betreffende medische hulpmiddelen"
  soort := .euVerordening
  id := some "CELEX:32017R0745"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R0745-20261109"

end Wetgeving.VerordeningMedischeHulpmiddelen
