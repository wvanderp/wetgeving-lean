-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.RegelingVoertuigen.H01.Kampeerwagen

/-!
# Regeling voertuigen

Verwijzingen en taken: `wetgeving/RegelingVoertuigen/README.md`. Formalisering per hoofdstuk in
`wetgeving/RegelingVoertuigen/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.RegelingVoertuigen

def regeling : Regelingsgegevens where
  map := "RegelingVoertuigen"
  naam := "Regeling voertuigen"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.RegelingVoertuigen
