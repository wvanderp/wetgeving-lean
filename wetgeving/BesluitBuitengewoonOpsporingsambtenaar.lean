-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.BesluitBuitengewoonOpsporingsambtenaar.H02.Bevoegdheid

/-!
# Besluit buitengewoon opsporingsambtenaar

Verwijzingen en taken: `wetgeving/BesluitBuitengewoonOpsporingsambtenaar/README.md`. Formalisering per hoofdstuk in
`wetgeving/BesluitBuitengewoonOpsporingsambtenaar/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.BesluitBuitengewoonOpsporingsambtenaar

def regeling : Regelingsgegevens where
  map := "BesluitBuitengewoonOpsporingsambtenaar"
  naam := "Besluit buitengewoon opsporingsambtenaar"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.BesluitBuitengewoonOpsporingsambtenaar
