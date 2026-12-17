-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Waterwet

Verwijzingen en taken: `wetgeving/Waterwet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Waterwet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Waterwet

def regeling : Regelingsgegevens where
  map := "Waterwet"
  naam := "Waterwet"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Waterwet
