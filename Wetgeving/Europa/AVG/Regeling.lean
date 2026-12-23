import Basis.Regeling
import Wetgeving.Europa.AVG.H02.Bewaren
import Wetgeving.Europa.AVG.H03.Inzage

/-! # Verordening (EU) 2016/679, Algemene verordening gegevensbescherming -/

namespace Wetgeving.AVG

def regeling : Regelingsgegevens where
  naam := "Verordening (EU) 2016/679, Algemene verordening gegevensbescherming"
  soort := .euVerordening
  id := some "CELEX:32016R0679"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32016R0679"

end Wetgeving.AVG
