-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Binnenvaartwet

Verwijzingen en taken: `wetgeving/Binnenvaartwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Binnenvaartwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Binnenvaartwet

def regeling : Regelingsgegevens where
  map := "Binnenvaartwet"
  naam := "Binnenvaartwet"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Binnenvaartwet
