-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Wegenverkeerswet1994.H01.Begrippen
import wetgeving.Wegenverkeerswet1994.H02.Verkeersgedrag

/-!
# Wegenverkeerswet 1994

Verwijzingen en taken: `wetgeving/Wegenverkeerswet1994/README.md`. Formalisering per hoofdstuk in
`wetgeving/Wegenverkeerswet1994/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Wegenverkeerswet1994

def regeling : Regelingsgegevens where
  map := "Wegenverkeerswet1994"
  naam := "Wegenverkeerswet 1994"
  id := some "BWBR0006622"
  bron := some "https://wetten.overheid.nl/BWBR0006622/2024-02-09"

end Wetgeving.Wegenverkeerswet1994
