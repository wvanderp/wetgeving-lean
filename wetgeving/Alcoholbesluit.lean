-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Alcoholbesluit

Verwijzingen en taken: `wetgeving/Alcoholbesluit/README.md`. Formalisering per hoofdstuk in
`wetgeving/Alcoholbesluit/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Alcoholbesluit

def regeling : Regelingsgegevens where
  map := "Alcoholbesluit"
  naam := "Alcoholbesluit"
  id := some "BWBR0044984"
  bron := some "https://wetten.overheid.nl/BWBR0044984/2024-02-09"

end Wetgeving.Alcoholbesluit
