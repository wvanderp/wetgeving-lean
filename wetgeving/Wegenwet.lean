-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Wegenwet.H02.Openbaarheid
import wetgeving.Wegenwet.H04.Onderhoud

/-!
# Wegenwet

Verwijzingen en taken: `wetgeving/Wegenwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Wegenwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Wegenwet

def regeling : Regelingsgegevens where
  map := "Wegenwet"
  naam := "Wegenwet"
  id := some "BWBR0001948"
  bron := some "https://wetten.overheid.nl/BWBR0001948/2024-02-09"

end Wetgeving.Wegenwet
