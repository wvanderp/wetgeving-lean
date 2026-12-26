import Basis.Regeling
import Wetgeving.Europa.VerordeningEIDAS.H01.Handtekening
import Wetgeving.Europa.VerordeningEIDAS.H02.Portemonnee
import Wetgeving.Europa.VerordeningEIDAS.H03.Vertrouwensdiensten

/-! # Verordening (EU) nr. 910/2014, eIDAS-verordening -/

namespace Wetgeving.VerordeningEIDAS

def regeling : Regelingsgegevens where
  naam := "Verordening (EU) nr. 910/2014, eIDAS-verordening"
  soort := .euVerordening
  id := some "CELEX:32014R0910"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02014R0910-20241018"

end Wetgeving.VerordeningEIDAS
