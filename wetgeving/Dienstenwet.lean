-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Dienstenwet.H01.Toepassing
import wetgeving.Dienstenwet.H05.Fictie

/-!
# Dienstenwet

Verwijzingen en taken: `wetgeving/Dienstenwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Dienstenwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Dienstenwet

def regeling : Regelingsgegevens where
  map := "Dienstenwet"
  naam := "Dienstenwet"
  id := some "BWBR0026759"
  bron := some "https://wetten.overheid.nl/BWBR0026759/2024-02-09"

end Wetgeving.Dienstenwet
