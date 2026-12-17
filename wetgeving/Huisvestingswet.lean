-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Huisvestingswet en opvolgend huisvestingsrecht

Verwijzingen en taken: `wetgeving/Huisvestingswet/README.md`. Formalisering per hoofdstuk in
`wetgeving/Huisvestingswet/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.Huisvestingswet

def regeling : Regelingsgegevens where
  map := "Huisvestingswet"
  naam := "Huisvestingswet en opvolgend huisvestingsrecht"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.Huisvestingswet
