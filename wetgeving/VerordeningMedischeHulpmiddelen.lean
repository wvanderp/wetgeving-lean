-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.VerordeningMedischeHulpmiddelen.H02.CEMarkering

/-!
# Verordening (EU) 2017/745 betreffende medische hulpmiddelen

Verwijzingen en taken: `wetgeving/VerordeningMedischeHulpmiddelen/README.md`. Formalisering per hoofdstuk in
`wetgeving/VerordeningMedischeHulpmiddelen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.VerordeningMedischeHulpmiddelen

def regeling : Regelingsgegevens where
  map := "VerordeningMedischeHulpmiddelen"
  naam := "Verordening (EU) 2017/745 betreffende medische hulpmiddelen"
  id := some "CELEX:02017R0745"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R0745-20230320"

end Wetgeving.VerordeningMedischeHulpmiddelen
