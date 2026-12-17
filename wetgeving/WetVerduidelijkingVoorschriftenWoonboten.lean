-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Wet verduidelijking voorschriften woonboten

Verwijzingen en taken: `wetgeving/WetVerduidelijkingVoorschriftenWoonboten/README.md`. Formalisering per hoofdstuk in
`wetgeving/WetVerduidelijkingVoorschriftenWoonboten/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.WetVerduidelijkingVoorschriftenWoonboten

def regeling : Regelingsgegevens where
  map := "WetVerduidelijkingVoorschriftenWoonboten"
  naam := "Wet verduidelijking voorschriften woonboten"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.WetVerduidelijkingVoorschriftenWoonboten
