-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Verdragen inzake de Schelde

Verwijzingen en taken: `wetgeving/Scheldeverdrag/README.md`. Formalisering per hoofdstuk in
`wetgeving/Scheldeverdrag/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Scheldeverdrag

def regeling : Regelingsgegevens where
  map := "Scheldeverdrag"
  naam := "Verdragen inzake de Schelde"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Scheldeverdrag
