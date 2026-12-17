-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Regeling omgevingsrecht

Verwijzingen en taken: `wetgeving/RegelingOmgevingsrecht/README.md`. Formalisering per hoofdstuk in
`wetgeving/RegelingOmgevingsrecht/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.RegelingOmgevingsrecht

def regeling : Regelingsgegevens where
  map := "RegelingOmgevingsrecht"
  naam := "Regeling omgevingsrecht"
  id := some "BWBR0027471"
  bron := some "https://wetten.overheid.nl/BWBR0027471/2023-12-31"

end Wetgeving.RegelingOmgevingsrecht
