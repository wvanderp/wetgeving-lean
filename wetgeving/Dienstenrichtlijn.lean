-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Dienstenrichtlijn.H01.Begrippen
import wetgeving.Dienstenrichtlijn.H03.Vergunningstelsels

/-!
# Dienstenrichtlijn (2006/123/EG)

Verwijzingen en taken: `wetgeving/Dienstenrichtlijn/README.md`. Formalisering per hoofdstuk in
`wetgeving/Dienstenrichtlijn/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Dienstenrichtlijn

def regeling : Regelingsgegevens where
  map := "Dienstenrichtlijn"
  naam := "Dienstenrichtlijn (2006/123/EG)"
  id := some "CELEX%3A32006L0123"
  bron := some "https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX%3A32006L0123"

end Wetgeving.Dienstenrichtlijn
