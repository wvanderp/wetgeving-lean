-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.RVV1990.H01.Begrippen
import wetgeving.RVV1990.H02.Signalen

/-!
# Reglement verkeersregels en verkeerstekens 1990

Verwijzingen en taken: `wetgeving/RVV1990/README.md`. Formalisering per hoofdstuk in
`wetgeving/RVV1990/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.RVV1990

def regeling : Regelingsgegevens where
  map := "RVV1990"
  naam := "Reglement verkeersregels en verkeerstekens 1990"
  id := some "BWBR0004825"
  bron := some "https://wetten.overheid.nl/BWBR0004825/2024-02-09"

end Wetgeving.RVV1990
