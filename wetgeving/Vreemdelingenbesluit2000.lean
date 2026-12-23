-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Vreemdelingenbesluit2000.H03.Verblijf
import wetgeving.Vreemdelingenbesluit2000.H08.Aanspraken

/-!
# Vreemdelingenbesluit 2000

Verwijzingen en taken: `wetgeving/Vreemdelingenbesluit2000/README.md`. Formalisering per hoofdstuk in
`wetgeving/Vreemdelingenbesluit2000/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Vreemdelingenbesluit2000

def regeling : Regelingsgegevens where
  map := "Vreemdelingenbesluit2000"
  naam := "Vreemdelingenbesluit 2000"
  id := some "BWBR0011825"
  bron := some "https://wetten.overheid.nl/BWBR0011825/2024-02-09"

end Wetgeving.Vreemdelingenbesluit2000
