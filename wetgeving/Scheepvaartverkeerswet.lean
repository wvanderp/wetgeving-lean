-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.Scheepvaartverkeerswet.H01.Begrippen
import wetgeving.Scheepvaartverkeerswet.H02.Verkeerstekens

/-!
# Scheepvaartverkeerswet

Verwijzingen en taken: `wetgeving/Scheepvaartverkeerswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Scheepvaartverkeerswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Scheepvaartverkeerswet

def regeling : Regelingsgegevens where
  map := "Scheepvaartverkeerswet"
  naam := "Scheepvaartverkeerswet"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Scheepvaartverkeerswet
