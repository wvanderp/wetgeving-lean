-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Binnenvaartpolitiereglement

Verwijzingen en taken: `wetgeving/Binnenvaartpolitiereglement/README.md`. Formalisering per hoofdstuk in
`wetgeving/Binnenvaartpolitiereglement/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Binnenvaartpolitiereglement

def regeling : Regelingsgegevens where
  map := "Binnenvaartpolitiereglement"
  naam := "Binnenvaartpolitiereglement"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Binnenvaartpolitiereglement
