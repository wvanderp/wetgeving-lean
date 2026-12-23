-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Vreemdelingenwet2000.H03.Verblijf
import wetgeving.Vreemdelingenwet2000.H08.Strafbepaling

/-!
# Vreemdelingenwet 2000

Verwijzingen en taken: `wetgeving/Vreemdelingenwet2000/README.md`. Formalisering per hoofdstuk in
`wetgeving/Vreemdelingenwet2000/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Vreemdelingenwet2000

def regeling : Regelingsgegevens where
  map := "Vreemdelingenwet2000"
  naam := "Vreemdelingenwet 2000"
  id := some "BWBR0011823"
  bron := some "https://wetten.overheid.nl/BWBR0011823/2024-02-09"

end Wetgeving.Vreemdelingenwet2000
