-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.AVG.H02.Bewaren

/-!
# Verordening (EU) 2016/679, Algemene verordening gegevensbescherming

Verwijzingen en taken: `wetgeving/AVG/README.md`. Formalisering per hoofdstuk in
`wetgeving/AVG/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.AVG

def regeling : Regelingsgegevens where
  map := "AVG"
  naam := "Verordening (EU) 2016/679, Algemene verordening gegevensbescherming"
  id := some "CELEX:32016R0679"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32016R0679"

end Wetgeving.AVG
