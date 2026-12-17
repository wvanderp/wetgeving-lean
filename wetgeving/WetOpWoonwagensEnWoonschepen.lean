-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Wet op Woonwagens en Woonschepen

Verwijzingen en taken: `wetgeving/WetOpWoonwagensEnWoonschepen/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetOpWoonwagensEnWoonschepen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetOpWoonwagensEnWoonschepen

def regeling : Regelingsgegevens where
  map := "WetOpWoonwagensEnWoonschepen"
  naam := "Wet op Woonwagens en Woonschepen"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.WetOpWoonwagensEnWoonschepen
