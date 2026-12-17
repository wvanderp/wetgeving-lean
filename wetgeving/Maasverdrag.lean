-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Verdragen inzake de Maas

Verwijzingen en taken: `wetgeving/Maasverdrag/README.md`. Formalisering per hoofdstuk in
`wetgeving/Maasverdrag/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Maasverdrag

def regeling : Regelingsgegevens where
  map := "Maasverdrag"
  naam := "Verdragen inzake de Maas"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Maasverdrag
