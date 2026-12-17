-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Wet beheer rijkswaterstaatswerken

Verwijzingen en taken: `wetgeving/WetBeheerRijkswaterstaatswerken/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetBeheerRijkswaterstaatswerken/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetBeheerRijkswaterstaatswerken

def regeling : Regelingsgegevens where
  map := "WetBeheerRijkswaterstaatswerken"
  naam := "Wet beheer rijkswaterstaatswerken"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.WetBeheerRijkswaterstaatswerken
