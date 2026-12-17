-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Herziene Rijnvaartakte

Verwijzingen en taken: `wetgeving/HerzieneRijnvaartakte/README.md`. Formalisering per hoofdstuk in
`wetgeving/HerzieneRijnvaartakte/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.HerzieneRijnvaartakte

def regeling : Regelingsgegevens where
  map := "HerzieneRijnvaartakte"
  naam := "Herziene Rijnvaartakte"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.HerzieneRijnvaartakte
