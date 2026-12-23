-- Gegenereerd door `tools/wetgeving.py sync`. Pas de README of de hoofdstukbestanden aan.
import wetgeving.Basis.Regeling
import wetgeving.ToezichthoudersNissewaard.H01.Aanwijzing

/-!
# Aanwijzingsbesluit Toezichthouder Algemene Plaatselijke Verordening

Verwijzingen en taken: `wetgeving/ToezichthoudersNissewaard/README.md`. Formalisering per hoofdstuk in
`wetgeving/ToezichthoudersNissewaard/H01` … `H10` (maak een hoofdstuk met `tools/wetgeving.py nieuw`).
-/

namespace Wetgeving.ToezichthoudersNissewaard

def regeling : Regelingsgegevens where
  map := "ToezichthoudersNissewaard"
  naam := "Aanwijzingsbesluit Toezichthouder Algemene Plaatselijke Verordening"
  id := some "CVDR639300"
  bron := some "https://lokaleregelgeving.overheid.nl/CVDR639300/1"

end Wetgeving.ToezichthoudersNissewaard
