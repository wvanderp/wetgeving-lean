-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Landelijk collecterooster CBF

Verwijzingen en taken: `wetgeving/CollecteroosterCBF/README.md`. Formalisering per hoofdstuk in
`wetgeving/CollecteroosterCBF/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.CollecteroosterCBF

def regeling : Regelingsgegevens where
  map := "CollecteroosterCBF"
  naam := "Landelijk collecterooster CBF"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.CollecteroosterCBF
