-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling

/-!
# Aanwijzingsbesluit aanplakborden

Verwijzingen en taken: `wetgeving/AanplakbordenNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/AanplakbordenNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.AanplakbordenNissewaard

def regeling : Regelingsgegevens where
  map := "AanplakbordenNissewaard"
  naam := "Aanwijzingsbesluit aanplakborden"
  id := some "CVDR639813"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639813/8"

end Wetgeving.AanplakbordenNissewaard
