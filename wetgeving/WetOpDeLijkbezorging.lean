-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.WetOpDeLijkbezorging.H04.As

/-!
# Wet op de lijkbezorging

Verwijzingen en taken: `wetgeving/WetOpDeLijkbezorging/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetOpDeLijkbezorging/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetOpDeLijkbezorging

def regeling : Regelingsgegevens where
  map := "WetOpDeLijkbezorging"
  naam := "Wet op de lijkbezorging"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.WetOpDeLijkbezorging
