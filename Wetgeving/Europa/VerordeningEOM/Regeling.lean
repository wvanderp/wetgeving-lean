import Basis.Regeling
import Wetgeving.Europa.VerordeningEOM.H03.Aanklagers
import Wetgeving.Europa.VerordeningEOM.H04.Bevoegdheid
import Wetgeving.Europa.VerordeningEOM.H05.Onderzoek

/-! # Verordening (EU) 2017/1939, instelling van het Europees Openbaar Ministerie -/

namespace Wetgeving.VerordeningEOM

def regeling : Regelingsgegevens where
  naam := "Verordening (EU) 2017/1939, instelling van het Europees Openbaar Ministerie"
  soort := .euVerordening
  id := some "CELEX:32017R1939"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R1939-20210110"

end Wetgeving.VerordeningEOM
