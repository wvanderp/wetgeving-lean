-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Waterstaatswet 1900

Verwijzingen en taken: `wetgeving/Waterstaatswet1900/README.md`. Formalisering per hoofdstuk in
`wetgeving/Waterstaatswet1900/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Waterstaatswet1900

def regeling : Regelingsgegevens where
  map := "Waterstaatswet1900"
  naam := "Waterstaatswet 1900"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Waterstaatswet1900
