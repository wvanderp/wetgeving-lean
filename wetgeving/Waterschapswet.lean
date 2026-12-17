-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Waterschapswet

Verwijzingen en taken: `wetgeving/Waterschapswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Waterschapswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Waterschapswet

def regeling : Regelingsgegevens where
  map := "Waterschapswet"
  naam := "Waterschapswet"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Waterschapswet
