import Basis.Regeling
import Wetgeving.Europa.Procedureverordening.H01.Autoriteiten
import Wetgeving.Europa.Procedureverordening.H02.RechtOmTeBlijven
import Wetgeving.Europa.Procedureverordening.H03.Afdoening
import Wetgeving.Europa.Procedureverordening.H03.Duur
import Wetgeving.Europa.Procedureverordening.H03.VeiligLand
import Wetgeving.Europa.Procedureverordening.H05.Beroep
import Wetgeving.Europa.Procedureverordening.H06.Termijnen
import Wetgeving.Europa.Procedureverordening.H06.Toepassing
import Wetgeving.Europa.Procedureverordening.Samenhang.Procedurerichtlijn

/-! # Procedureverordening (Verordening (EU) 2024/1348) -/

namespace Wetgeving.Procedureverordening

def regeling : Regelingsgegevens where
  naam := "Verordening (EU) 2024/1348 tot vaststelling van een gemeenschappelijke procedure voor internationale bescherming (Procedureverordening)"
  soort := .euVerordening
  id := some "CELEX:32024R1348"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02024R1348-20260227"

end Wetgeving.Procedureverordening
