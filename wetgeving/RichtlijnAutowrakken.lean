-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Richtlijn 2000/53/EG betreffende autowrakken

Verwijzingen en taken: `wetgeving/RichtlijnAutowrakken/README.md`. Formalisering per hoofdstuk in
`wetgeving/RichtlijnAutowrakken/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.RichtlijnAutowrakken

def regeling : Regelingsgegevens where
  map := "RichtlijnAutowrakken"
  naam := "Richtlijn 2000/53/EG betreffende autowrakken"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.RichtlijnAutowrakken
