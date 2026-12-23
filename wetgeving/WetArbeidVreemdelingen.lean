-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetArbeidVreemdelingen.H01.Verbod

/-!
# Wet arbeid vreemdelingen

Verwijzingen en taken: `wetgeving/WetArbeidVreemdelingen/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetArbeidVreemdelingen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetArbeidVreemdelingen

def regeling : Regelingsgegevens where
  map := "WetArbeidVreemdelingen"
  naam := "Wet arbeid vreemdelingen"
  id := some "BWBR0007149"
  bron := some "https://wetten.overheid.nl/BWBR0007149/2024-02-09"

end Wetgeving.WetArbeidVreemdelingen
