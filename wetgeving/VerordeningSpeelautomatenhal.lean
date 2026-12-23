-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.VerordeningSpeelautomatenhal.H01.Speelautomatenhal

/-!
# Verordening speelautomatenhal

Verwijzingen en taken: `wetgeving/VerordeningSpeelautomatenhal/README.md`. Formalisering per hoofdstuk in
`wetgeving/VerordeningSpeelautomatenhal/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.VerordeningSpeelautomatenhal

def regeling : Regelingsgegevens where
  map := "VerordeningSpeelautomatenhal"
  naam := "Verordening speelautomatenhal"
  id := some "CVDR398791"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR398791/1"

end Wetgeving.VerordeningSpeelautomatenhal
