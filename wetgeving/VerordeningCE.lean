-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.VerordeningCE.H04.Markering

/-!
# Verordening (EG) nr. 765/2008

Verwijzingen en taken: `wetgeving/VerordeningCE/README.md`. Formalisering per hoofdstuk in
`wetgeving/VerordeningCE/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.VerordeningCE

def regeling : Regelingsgegevens where
  map := "VerordeningCE"
  naam := "Verordening (EG) nr. 765/2008"
  id := some "CELEX:02008R0765"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02008R0765-20210716"

end Wetgeving.VerordeningCE
